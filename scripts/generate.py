#!/usr/bin/env python3
"""ボート日和 GitHub Pages版 生成スクリプト v7（v6監査修正 2026-12-14）。
v7修正: 403同一実行内停止(水面二重取得/払戻継続/並列残弾/429/mbrace当日)・
部分Bファイルの当日トップアップ・穴大穴の表示6点との重複排除・実績レース単位台帳
(部分確定/中止/前日確定/訂正差分)・原子書き込み+render防御+390px・stateロック/
破損フォールバック/型正規化/鮮度キャッシュ使用回も更新時刻は進める（遮断・失敗時のみ凍結）。Mac依存なし
(GitHub Actions ubuntu + 標準ライブラリ、7zはzip/平文なら不要)。
前夜プリ生成: 翌日Bファイルを夜のうちに取得・採点し state.next_day に保持。
朝はネットワーク無しで昇格して当日ページを即公開し、水面・払戻は後付けで enrich する。
生成途中でtimeout killされても、チェックポイント書き込み済みstateをworkflowがcommitする。
公式Bファイル（出走表）＋boatrace.jp（水面・払戻）を取得し、自信度モデルで
上位25%レースを選び、静的HTMLを生成する。取得できない項目は「未取得」。
状態（実績・当日レース・結果）は data/state.json に保持し、Actionsがコミットする。
"""
import copy, gzip, html, io, itertools, json, math, os, random, re, socket, subprocess, sys, tempfile, threading, time, unicodedata, urllib.error, urllib.request, zipfile
try:
    import fcntl
except ImportError:  # 非POSIXでも生成自体は止めない
    fcntl=None
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path

def _detect_root():
    env=os.environ.get("BOAT_ROOT")
    if env: return Path(env).expanduser().resolve()
    here=Path(__file__).resolve().parent
    for cand in (here, here.parent, here/"boat-biyori-pages"):
        if (cand/"data/state.json").exists(): return cand
    return here.parent  # 配置先 scripts/generate.py の従来規約
ROOT = _detect_root()
JST = timezone(timedelta(hours=9))
VENUES = {1:"桐生",2:"戸田",3:"江戸川",4:"平和島",5:"多摩川",6:"浜名湖",7:"蒲郡",8:"常滑",
9:"津",10:"三国",11:"びわこ",12:"住之江",13:"尼崎",14:"鳴門",15:"丸亀",16:"児島",
17:"宮島",18:"徳山",19:"下関",20:"若松",21:"芦屋",22:"福岡",23:"唐津",24:"大村"}
CLASS_BONUS = {"A1":0.5,"A2":0.25,"B1":0.0,"B2":-0.3}
# 採点モデルの版。係数を変えたら必ず上げる。前夜プリ生成分が旧版のまま昇格すると
# conf尺度と自信度%換算表が食い違う（2026-12-17 全部55%事故）ため、版で判定する。
MODEL_VERSION = "A-20261217"
TAILWIND_DIR = {"びわこ":"北","江戸川":"南","平和島":"南","浜名湖":"北西","多摩川":"東",
"芦屋":"北西","鳴門":"北西","津":"南東","三国":"北西","桐生":"南","丸亀":"南西"}
DIRS = ["北","北東","東","南東","南","南西","西","北西"]
# 403対策(2026-12-13): UA単独でなく通常ブラウザ相当のヘッダ一式を一貫して送る。
# UAローテーション/IPローテーション等の回避策は使わない(遮断を悪化させる)。
UA = {"User-Agent":"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
      "Accept":"text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
      "Accept-Language":"ja,en-US;q=0.8,en;q=0.6",
      "Accept-Encoding":"gzip",
      "Referer":"https://www.boatrace.jp/"}

class BlockedError(RuntimeError):
    """403/429遮断。その実行では同一ホストへ二度と投げない合図。"""
    def __init__(self,msg,retry_after=None):
        super().__init__(msg); self.retry_after=retry_after
_BLOCKED_HOSTS=set(); _BLOCKED_LOCK=threading.Lock()
def _host_of(url):
    m=re.match(r"https?://([^/]+)",url); return m.group(1) if m else ""
def _mark_blocked(url):
    with _BLOCKED_LOCK: _BLOCKED_HOSTS.add(_host_of(url))
def _is_blocked(url):
    with _BLOCKED_LOCK: return _host_of(url) in _BLOCKED_HOSTS

# 全リクエスト共通レート制限: 開始間隔8秒+ジッタ（2026-12-18遮断再発で5→8）。
_RATE_LOCK=threading.Lock(); _RATE_LAST=[0.0]
def _rate_wait():
    # 予約時刻だけロック内で決め、sleepはロック外（並列スレッドを直列化し過ぎない）
    with _RATE_LOCK:
        slot=max(time.time(),_RATE_LAST[0]+8.0+random.uniform(0,3.0))
        _RATE_LAST[0]=slot
    wait=slot-time.time()
    if wait>0: time.sleep(wait)

# 取得診断（P0 2026-12-13）: 失敗内訳をstate logへ残すための集計
DIAG={"attempts":0,"seconds":0.0,"fail":{}}
_DIAG_LOCK=threading.Lock()
def _diag_fail(kind):
    with _DIAG_LOCK: DIAG["fail"][kind]=DIAG["fail"].get(kind,0)+1
def diag_snapshot():
    with _DIAG_LOCK:
        return {"attempts":DIAG["attempts"],"seconds":DIAG["seconds"],"fail":dict(DIAG["fail"])}
def diag_line(label,before):
    now=diag_snapshot()
    fails={k:v-before["fail"].get(k,0) for k,v in now["fail"].items() if v-before["fail"].get(k,0)>0}
    fail_txt=" ".join(f"{k}x{v}" for k,v in sorted(fails.items())) or "なし"
    return (f"{label}診断 試行{now['attempts']-before['attempts']}回 "
            f"所要{now['seconds']-before['seconds']:.1f}秒 失敗[{fail_txt}]")

def _err_kind(e):
    if isinstance(e,urllib.error.HTTPError): return f"HTTP{e.code}"
    if isinstance(e,(TimeoutError,socket.timeout)): return "timeout"
    if isinstance(e,urllib.error.URLError):
        r=getattr(e,"reason",None)
        if isinstance(r,(TimeoutError,socket.timeout)) or "timed out" in str(r).lower(): return "timeout"
        return f"URLError:{type(r).__name__ if r else ''}"
    return type(e).__name__

def _retryable(e):
    # 再試行はタイムアウト/5xx/429のみ。403/404等は再試行しない（負荷増幅防止）
    if isinstance(e,urllib.error.HTTPError): return e.code==429 or 500<=e.code<600
    return _err_kind(e)=="timeout"

MAX_BYTES=8*1024*1024
# 1生成あたりboatrace.jp総リクエスト上限（2026-12-18遮断再発対策）。
# 生成は約5分間隔のため、水面を予算外にすると水面最大6+払戻/オッズ5=11件/生成
# （最大130件/時）になり403を繰り返した。水面含め総量2件/生成に固定する（案A 2027-01-01）。
# 水面→払戻一覧→オッズの順に使うため、予算切れは補助表示（オッズ）から落ちる。
BOATRACE_BUDGET=2;  # 案A 2027-01-01: 4→2
_BUDGET_USED=[0]; _BUDGET_LOCK=threading.Lock()
def _budget_take(url):
    if "boatrace.jp" not in _host_of(url): return
    with _BUDGET_LOCK:
        if _BUDGET_USED[0]>=BOATRACE_BUDGET:
            raise RuntimeError(f"boatrace request budget {BOATRACE_BUDGET}/run exhausted")
        _BUDGET_USED[0]+=1
def fetch(url, timeout=30, max_attempts=3):
    # timeoutは総予算（ソケット単位ではない）。遅延ドリップ/巨大応答で実行枠を潰さない。
    if _is_blocked(url):
        raise BlockedError(f"blocked earlier in this run: {_host_of(url)}")
    last=None; deadline=time.time()+timeout*max_attempts+30
    for i in range(max_attempts):
        t0=time.time()
        _budget_take(url)
        with _DIAG_LOCK: DIAG["attempts"]+=1
        try:
            _rate_wait()
            if _is_blocked(url):  # レート待ち中に他スレッドが403を受けた
                raise BlockedError(f"blocked earlier in this run: {_host_of(url)}")
            req=urllib.request.Request(url,headers=UA)
            with urllib.request.urlopen(req,timeout=timeout) as r:
                chunks=[]; total=0
                while True:
                    if time.time()>deadline: raise TimeoutError("fetch total deadline")
                    chunk=r.read(65536)
                    if not chunk: break
                    total+=len(chunk)
                    if total>MAX_BYTES: raise RuntimeError(f"response too large >{MAX_BYTES}")
                    chunks.append(chunk)
                data=b"".join(chunks)
                if r.headers.get("Content-Encoding")=="gzip":
                    data=gzip.GzipFile(fileobj=io.BytesIO(data)).read(MAX_BYTES+1)
                    if len(data)>MAX_BYTES: raise RuntimeError("gzip expanded too large")
            with _DIAG_LOCK: DIAG["seconds"]+=time.time()-t0
            return data
        except BlockedError:
            raise
        except Exception as e:
            with _DIAG_LOCK: DIAG["seconds"]+=time.time()-t0
            _diag_fail(_err_kind(e)); last=e
            if isinstance(e,urllib.error.HTTPError) and e.code in (403,429):
                _mark_blocked(url)
                ra=None
                try: ra=float(e.headers.get("Retry-After")) if e.headers else None
                except (TypeError,ValueError): ra=None
                raise BlockedError(f"{e.code} blocked: {url}",retry_after=ra) from e
            if i>=max_attempts-1 or not _retryable(e): break
            wait=min(30,2*(2**i))+random.uniform(0,1)  # 指数バックオフ+ジッタ
            if isinstance(e,urllib.error.HTTPError):
                ra=e.headers.get("Retry-After") if e.headers else None
                try: wait=max(wait,min(60,float(ra)))
                except (TypeError,ValueError): pass
            time.sleep(wait)
    raise last

def wind_class(venue, wind_dir):
    base = TAILWIND_DIR.get(venue)
    if base is None or wind_dir not in DIRS: return None
    d = min(abs(DIRS.index(wind_dir)-DIRS.index(base))%8, 8-abs(DIRS.index(wind_dir)-DIRS.index(base))%8)
    return "tail" if d<=1 else "head" if d>=3 else "cross"

def wind_dir_from_icons(raw_html):
    """beforeinfoの風向アイコンclassから方角（吹いてくる向き）を復元する。

    公式ページに「風向 北」のようなテキストは無く、風向は
    <div class="weather1_bodyUnit is-windDirection">
      <p class="weather1_bodyUnitImage is-wind12"></p></div>
    の番号だけで表される（2026-12-14実HTMLで確認。旧パーサはタグ除去後の
    テキストを検索していたため全場nullだった）。
    is-windN: コース図（スタンド下・1マーク右）上の矢印＝風の吹いていく向き。
      1=上向きから時計回り22.5度刻み、17=無風。
    is-directionN: 同じ図で北が指す向き。1=北が上から時計回り22.5度刻み。
    よって吹いていく方位角=(Nwind-Ndir)*22.5度、吹いてくる方角はその反対。
    16方位を8方位へ丸める（中間は時計回り側へ寄せる）。
    無風(17)・アイコン欠落・範囲外はNone（推測しない）。
    """
    wm=re.search(r"is-windDirection[\s\S]{0,300}?weather1_bodyUnitImage\s+is-wind(\d{1,2})\b",raw_html)
    dm=re.search(r"weather1_bodyUnit is-direction[\s\S]{0,300}?weather1_bodyUnitImage\s+is-direction(\d{1,2})\b",raw_html)
    if not wm or not dm: return None
    wind_no, dir_no = int(wm.group(1)), int(dm.group(1))
    if wind_no==17: return None  # 無風
    if not (1<=wind_no<=16 and 1<=dir_no<=16): return None
    # steps: 吹いてくる方角を16方位で表した値（0=北,2=北東,4=東,…,14=北西）
    steps=((wind_no-dir_no)%16+8)%16
    return DIRS[((steps+1)//2)%8]

class Model:
    def __init__(self, params):
        # 形式変化で即死しない: 欠落/非数は既定値へ寄せる
        params=params if isinstance(params,dict) else {}
        vir=params.get("venue_in_rate") or {}
        self.vir={str(k):float(v) for k,v in vir.items()
                  if isinstance(v,(int,float)) and math.isfinite(v)} or {"_":0.53}
        ms=params.get("makuri_share") or {}
        self.ms={}
        for k,v in ms.items():
            try:
                if isinstance(v,(int,float)) and math.isfinite(v): self.ms[int(k)]=float(v)
            except (TypeError,ValueError): pass
        il=params.get("in_lose") or {}
        def _nums(k,n):
            v=il.get(k) if isinstance(il,dict) else None
            if isinstance(v,list) and len(v)==n and all(isinstance(x,(int,float)) and math.isfinite(x) for x in v):
                return [float(x) for x in v]
            return None
        self.il_w=_nums("weights",9); self.il_mu=_nums("mu",8); self.il_sd=_nums("sd",8)
        wp=params.get("win_prob") or {}
        self.wp_a=wp.get("a") if isinstance(wp,dict) and isinstance(wp.get("a"),(int,float)) else None
        _b=wp.get("bias") if isinstance(wp,dict) else None
        self.wp_bias=[float(x) for x in _b] if isinstance(_b,list) and len(_b)==6 and all(isinstance(x,(int,float)) for x in _b) else None
        self.wp_gamma=float(wp.get("gamma") or 0.7) if isinstance(wp,dict) else 0.7
        self.wp_scale=float(wp.get("main_scale") or 1.0) if isinstance(wp,dict) else 1.0
        rates = sorted(self.vir.items(), key=lambda kv: kv[1])
        self.in_weak = {v for v,_ in rates[:8]}
        self.in_strong = {v for v,_ in rates[-8:]}
    def tickets(self, venue, wind_dir, wind_speed, wave_cm, racers, exclude=()):
        boats=sorted(r.get('boat') for r in racers)
        if boats!=[1,2,3,4,5,6]: raise ValueError(f'racers incomplete boats={boats}')
        wc = wind_class(venue, wind_dir); wind = wind_speed or 0; wave = wave_cm or 0
        rough = wind>=5 or wave>=5
        in_adj = (self.vir.get(venue,0.53)-0.53)*2.0
        # 係数A段階(2026-12-16): 全国勝率0.2/当地0.1/1号艇1.5/3号艇0.35/まくり率1.0。
        # 公式B/K検証(9月選択→10/1-12/14評価)で頭49.8→56.4%・6点内28.3→34.9%。
        bs = []
        for r in sorted(racers, key=lambda x:x["boat"]):
            b=r["boat"]; s=0.2*(r.get("win") or 0)+0.1*(r.get("local_win") or 0)+(r.get("motor2") or 0)/100.0+CLASS_BONUS.get(r.get("cls"),0.0)
            if b==1: s+=1.5+in_adj
            elif b==2: s+=0.6
            elif b==3: s+=0.35
            if rough:
                if b==1: s-=0.10
                elif b>=4: s+=0.08
            if wc=="tail" and wind>=3:
                if b==1: s+=0.15
                elif b==2: s+=0.10
            if wc=="head" and wind>=3:
                if b==1: s-=0.05
                elif b in (3,4): s+=0.12
            if b>=3: s+=(self.ms.get(r.get("racer_no"),0.30)-0.30)*1.0
            bs.append(s)
        ranked = sorted(itertools.permutations(range(6),3),
                        key=lambda p:-(bs[p[0]]+0.55*bs[p[1]]+0.35*bs[p[2]]))
        scores = [bs[p[0]]+0.55*bs[p[1]]+0.35*bs[p[2]] for p in ranked]
        conf = scores[0]-scores[5]
        by_boat = {r["boat"]:r for r in racers}; cand=[]
        for i in range(3,24):
            t=ranked[i]; adj=scores[i]; head=t[0]+1
            if wc=="head" and wind>=3 and head>=3: adj+=0.15
            if wc=="tail" and wind>=3 and head==2: adj+=0.15
            if rough and head>=4: adj+=0.10
            if venue in self.in_weak and head>=4: adj+=0.08
            if venue in self.in_strong and head==1: adj+=0.08
            adj += (self.ms.get(by_boat[head].get("racer_no"),0.30)-0.30)*0.3
            cand.append((adj,t))
        cand.sort(key=lambda x:-x[0])
        six = ranked[:3]+[t for _,t in cand[:3]]
        fmt_t=lambda t:"-".join(str(x+1) for x in t)
        # 穴G: 7〜20位で頭が土台3点の頭と違う最上位（的中率約2.5%のおまけ提示）
        base_heads={t[0]+1 for t in ranked[:3]}
        six_set=set(six)
        # 後付け時は表示中の6点(exclude)と重ならないこと。穴と大穴同士も重ねない。
        excl=six_set|{tuple(int(x)-1 for x in t.split("-")) for t in exclude  # 内部組番は0始まり
                      if isinstance(t,str) and re.fullmatch(r"[1-6]-[1-6]-[1-6]",t)}
        # 穴: 7〜20位候補を順位順に保持し、公式オッズ20〜99.9倍の最上位だけ
        # 表示する（案A 2026-12-16）。20倍未満・100倍以上は穴と名乗らない。
        ana_cand_t=[t for t in ranked[6:20] if t[0]+1 not in base_heads and t not in excl]
        ana=ana_cand_t[0] if ana_cand_t else None
        if ana is not None: excl=excl|{ana}
        # 大穴: 21〜90位で頭5/6号艇の候補を順位順に保持し、公式3連単オッズ
        # 100倍以上（万舟級）の最上位だけを表示する（2026-12-16ボス決定）。
        # オッズ未確認の候補は表示しない（40倍の大穴を出した反省）。
        oana_cand_t=[t for t in ranked[20:90] if t[0]+1 in (5,6) and t not in excl]
        oana=oana_cand_t[0] if oana_cand_t else None
        def tags(t):
            if t is None: return []
            out=[]
            if rough: out.append("🌊荒れ水面")
            if wc=="head" and wind>=3: out.append("向かい風")
            if venue in self.in_weak: out.append("イン弱い場")
            head=t[0]+1
            if self.ms.get(by_boat[head].get("racer_no"),0.30)>=0.39:
                out.append("まくり型")
            return out
        # 1号艇が敗れる確率: A係数・公式B/K 2026-08-01〜12-14で再較正（帯別加重MAE 1.16pt、表示80%上限）。
        in_lose=None; labels=[]
        if self.il_w and self.il_mu and self.il_sd:
            b1=by_boat[1]
            feats=[bs[0]-max(bs[1:]), self.vir.get(venue,0.53), b1.get("win") or 0,
                   max((by_boat[b].get("win") or 0) for b in range(2,7)),
                   max(self.ms.get(by_boat[b].get("racer_no"),0.30) for b in range(3,7)),
                   1.0 if rough else 0.0,
                   1.0 if (wc=="head" and wind>=3) else 0.0,
                   1.0 if (wc=="tail" and wind>=3) else 0.0]
            z=self.il_w[0]+sum(self.il_w[i+1]*(feats[i]-self.il_mu[i])/(self.il_sd[i] or 1)
                               for i in range(8))
            in_lose=round(min(0.80,max(0.15,1/(1+math.exp(-z)))),3)
            if in_lose>=0.65: labels.append("荒れる候補")
            if in_lose<=0.25: labels.append("本命・鉄板候補")
            # 万舟枠ラベルはオッズ100倍以上の大穴が確定してから付ける
        # 6艇1着確率: 艇スコアsoftmax（A係数で再較正、帯別加重MAE 0.45pt、表示80%上限）。
        # 損益分岐オッズ: Plackett-Luce γ・本体補正も再較正（帯別加重MAE 0.30pt）。
        # 穴・大穴は較正誤差が大きいため損益分岐を表示しない。
        extras={"win_prob":None,"are_band":None,"danger":False,"breakeven":None,
                "ana_cands":[{"t":fmt_t(t),"tags":tags(t)} for t in ana_cand_t],
                "ana_odds":None,"ana_odds_at":None,
                "oana_cands":[{"t":fmt_t(t),"tags":tags(t)} for t in oana_cand_t],
                "oana_odds":None,"oana_odds_at":None}
        if self.wp_a is not None and self.wp_bias:
            zz=[self.wp_a*bs[i]+self.wp_bias[i] for i in range(6)]
            mx=max(zz); ex=[math.exp(v-mx) for v in zz]; tot=sum(ex)
            wp=[v/tot for v in ex]
            extras["win_prob"]=[round(min(0.80,v),3) for v in wp]
            if in_lose is not None:
                extras["are_band"]=("☀️イン鉄板" if in_lose<0.25 else "🌤イン有利" if in_lose<0.40
                    else "🌦イン不安" if in_lose<0.55 else "🌧イン飛び警戒" if in_lose<0.65 else "⛈イン総崩れ級")
            # 危険な本命: A1級1号艇なのに1着確率45%未満（後半n=262、勝率57.6% vs A1全体70.5%、万舟22.1%）
            extras["danger"]=bool(by_boat[1].get("cls")=="A1" and wp[0]<0.45)
            q=[v**self.wp_gamma for v in wp]; qs=sum(q); be=[]
            for t in six:
                pr=q[t[0]]/qs*q[t[1]]/(qs-q[t[0]])*q[t[2]]/(qs-q[t[0]]-q[t[1]])*self.wp_scale
                be.append(round(1.0/pr,1) if pr>0 else None)
            extras["breakeven"]=be
        return ([fmt_t(t) for t in six], round(conf,3),
                fmt_t(ana) if ana else None, fmt_t(oana) if oana else None,
                tags(ana), tags(oana), in_lose, labels, extras)

FW = str.maketrans("０１２３４５６７８９Ｒ：","0123456789R:")
def _norm(line):
    # Bファイルは全角混じり（１Ｒ・Ｈ１８００ｍ・全角空白・全角数字）。
    # NFKCで半角へ寄せてから照合する（旧実装はＨ/ｍが残りレース行が全滅した）。
    return unicodedata.normalize("NFKC",line).translate(FW)

def parse_bfile(text):
    entries=[]; jcd=None; race=None; deadline=None; title=""
    cur=None
    for raw in text.splitlines():
        line=_norm(raw)
        m=re.search(r"(\d{2})\s*BBGN",line)
        if m:
            jcd=int(m.group(1))
            if not 1<=jcd<=24: jcd=None
            race=None; cur=None; continue
        # レース行: 「1R 予選 H1800m 電話投票締切予定10:30」等の緩い形。
        # 締切時刻が別行/欠落でもレース番号だけ拾う。
        m=re.match(r"^\s*(\d{1,2})\s*R(?![0-9A-Za-z])\s*(\S.*)$",line)
        if m and jcd and 1<=int(m.group(1))<=12:
            race=int(m.group(1)); cur=None
            rest=m.group(2)
            tm=re.search(r"(\d{1,2}):(\d{2})",rest) or re.search(r"(\d{1,2})時(\d{2})分",rest)
            deadline=(f"{int(tm.group(1)):02d}:{tm.group(2)}" if tm and int(tm.group(1))<=23 and int(tm.group(2))<=59 else None)
            title=re.sub(r"\s*H\s*1800\s*m.*$","",rest).strip()
            title=re.sub(r"\s*電話投票.*$","",title).strip()
            continue
        if jcd and race and cur is None and "締切" in line:
            tm=re.search(r"(\d{1,2}):(\d{2})",line) or re.search(r"(\d{1,2})時(\d{2})分",line)
            if tm: deadline=f"{int(tm.group(1)):02d}:{tm.group(2)}"
            continue
        # 選手行: 艇番 登録番号 名前 支部 体重 級別 全国勝率 2率 当地勝率 2率 モーター番号 2率 …
        # 体重と級別の空白有無・名前への登録番号密着など固定長の揺れを許容し、
        # 級別の後ろの数値列をトークンで拾う。
        m=re.match(r"^\s*([1-6])\s+(\d{4,5})(?!\d).*?(A1|A2|B1|B2)(?![0-9A-Za-z])\s*(.*)$",line)
        if m and jcd and race:
            nums=re.findall(r"\d+(?:\.\d+)?",m.group(4))
            if len(nums)<4: continue
            nums+=["0"]*(6-len(nums))
            # 列ずれ検知: 勝率0-10/当地0-10/モーター2率0-100を外れたらその行を捨てる
            if not (0<=float(nums[0])<=10 and 0<=float(nums[2])<=10 and 0<=float(nums[5])<=100): continue
            boat=int(m.group(1))
            if cur is None or cur["jcd"]!=jcd or cur["race_no"]!=race:
                cur={"jcd":jcd,"venue":VENUES.get(jcd,str(jcd)),"race_no":race,
                     "title":title,"deadline":deadline,"racers":[]}
                entries.append(cur)
            if any(r["boat"]==boat for r in cur["racers"]): continue
            cur["racers"].append({"boat":boat,"racer_no":int(m.group(2)),
                "cls":m.group(3),"win":float(nums[0]),"local_win":float(nums[2]),
                "motor2":float(nums[5])})
    return [e for e in entries if len(e["racers"])==6]

def decode_bfile(raw):
    """cp932/shift_jis/euc_jp/utf-8を試し、BBGN・級別が最も拾える読みを選ぶ。"""
    best=None
    for enc in ("cp932","shift_jis","euc_jp","utf-8"):
        try: text=raw.decode(enc)
        except (UnicodeDecodeError,LookupError): continue
        score=text.count("BBGN")*10+len(re.findall(r"\b[AB][12]\b",_norm(text)))-text.count("�")*5
        if best is None or score>best[0]: best=(score,text)
    return best[1] if best else raw.decode("cp932",errors="replace")

def parse_bfile_loose(text):
    """形式変化対策2: 級別表記が変わっても拾える緩い選手行パーサ（主パーサ0件時のみ）。
    艇番+登録番号+数値列だけで構成し、級別は取れれば取る。"""
    entries=[]; jcd=None; race=None; deadline=None; title=""; cur=None
    for raw in text.splitlines():
        line=_norm(raw)
        m=re.search(r"(\d{2})\s*BBGN",line)
        if m:
            jcd=int(m.group(1))
            if not 1<=jcd<=24: jcd=None
            race=None; cur=None; continue
        m=re.match(r"^\s*(\d{1,2})\s*R(?![0-9A-Za-z])\s*(\S.*)$",line)
        if m and jcd and 1<=int(m.group(1))<=12:
            race=int(m.group(1)); cur=None; rest=m.group(2)
            tm=re.search(r"(\d{1,2}):(\d{2})",rest)
            deadline=(f"{int(tm.group(1)):02d}:{tm.group(2)}" if tm and int(tm.group(1))<=23 and int(tm.group(2))<=59 else None)
            title=re.sub(r"\s*H\s*1800\s*m.*$","",rest).strip()
            continue
        m=re.match(r"^\s*([1-6])\s+(\d{4,5})(?!\d)\s+(.*)$",line)
        if m and jcd and race:
            rest=m.group(3)
            cm=re.search(r"(A1|A2|B1|B2)",rest)
            nums=re.findall(r"\d+(?:\.\d+)?",rest[cm.end():] if cm else rest)
            if not cm and nums and float(nums[0])>20:
                nums=nums[1:]  # 級別なし時は先頭の体重を落として勝率から読む
            if len(nums)<4: continue
            nums+=["0"]*(6-len(nums))
            # 列ずれ検知: 勝率0-10/当地0-10/モーター2率0-100を外れたらその行を捨てる
            if not (0<=float(nums[0])<=10 and 0<=float(nums[2])<=10 and 0<=float(nums[5])<=100): continue
            boat=int(m.group(1))
            if cur is None or cur["jcd"]!=jcd or cur["race_no"]!=race:
                cur={"jcd":jcd,"venue":VENUES.get(jcd,str(jcd)),"race_no":race,
                     "title":title,"deadline":deadline,"racers":[]}
                entries.append(cur)
            if any(r["boat"]==boat for r in cur["racers"]): continue
            cur["racers"].append({"boat":boat,"racer_no":int(m.group(2)),
                "cls":cm.group(1) if cm else "B1","win":float(nums[0]),
                "local_win":float(nums[2]),"motor2":float(nums[5])})
    return [e for e in entries if len(e["racers"])==6]

def _entries_from_texts(texts):
    entries=[]; text=""
    for t in texts:
        got=parse_bfile(t) or parse_bfile_loose(t)
        if len(got)>len(entries): entries, text = got, t
        if not text: text=t
    return entries, text

def entries_complete(entries):
    """部分公開（ナイター場未掲載等）を「完成」と誤認しないための目安。"""
    venues={e["jcd"] for e in entries}
    return len(venues)>=6 and len(entries)>=len(venues)*10

def fetch_entries(day):
    raw=None; url=None; last=None
    for name in (f"b{day:%y%m%d}.lzh",f"B{day:%y%m%d}.lzh",
                 f"b{day:%y%m%d}.LZH",f"B{day:%y%m%d}.LZH"):
        url=f"https://www1.mbrace.or.jp/od2/B/{day:%Y%m}/{name}"
        try:
            cand=fetch(url,timeout=12,max_attempts=1)
        except BlockedError:
            raise  # 403/429で候補を叩き続けない
        except urllib.error.HTTPError as e:
            last=e
            if e.code==404: continue  # 大文字小文字の揺れは404の時だけ次候補
            raise
        except Exception as e:
            last=e; continue
        if len(cand)>=100 and (cand[2:5]==b"-lh" or cand[:2]==b"PK" or b"BBGN" in cand[:200000]):
            raw=cand; break
        # 200だがアーカイブでない（遮断HTML等）: 残り候補へ投げず即失敗として残す
        raise RuntimeError(f"Bファイル応答がアーカイブでない size={len(cand)} head={cand[:120]!r} url={url}")
    if raw is None:
        raise RuntimeError(f"Bファイル全候補失敗 last={last!r}")
    texts=[]
    if raw[:2]==b"PK":  # zip形式へ変わっても標準ライブラリで読める（7z不要）
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            for info in z.infolist():
                if info.is_dir() or info.file_size>MAX_BYTES: continue
                texts.append(decode_bfile(z.read(info)))
    elif b"BBGN" in raw[:200000] and raw[2:5]!=b"-lh":  # 平文txt直配布への変化
        texts=[decode_bfile(raw)]
    else:
        with tempfile.TemporaryDirectory(prefix="boat-b-") as td:
            arc=Path(td)/"b.lzh"; arc.write_bytes(raw)
            out=Path(td)/"out"; out.mkdir()
            try:
                r=subprocess.run(["7z","x","-y",f"-o{out}",str(arc)],
                                 capture_output=True,text=True,timeout=30)
            except FileNotFoundError as e:
                raise RuntimeError("7zが無いためLZH展開不可（workflowでp7zip-full導入が必要）") from e
            except subprocess.TimeoutExpired as e:
                raise RuntimeError("7z展開timeout 30秒") from e
            if r.returncode!=0:
                raise RuntimeError(f"7z展開失敗 rc={r.returncode} stdout={r.stdout[-500:]} stderr={r.stderr[-500:]}")
            files=[q for q in out.rglob("*") if q.is_file() and q.stat().st_size<=MAX_BYTES]
            txts=[q for q in files if q.suffix.lower()==".txt"] or files
            if not txts:
                raise RuntimeError(f"展開後にファイルなし 7z出力={r.stdout[-500:]}")
            texts=[decode_bfile(q.read_bytes()) for q in txts]
    entries, text = _entries_from_texts(texts)
    if not entries:
        lines=text.splitlines()
        diag=(f"行数={len(lines)} BBGN={text.count('BBGN')} "
              f"級別={len(re.findall(r'[AB][12]',_norm(text)))} "
              f"締切={text.count('締切')}")
        head=" / ".join(_norm(l).strip()[:120] for l in lines[:20])
        raise RuntimeError(f"Bファイル解析0件 {diag} 先頭20行: {head}")
    return entries

class WaterNotPublished(Exception):
    pass

WATER_STATS={"notpub":0,"failed":0}

def fetch_water(day, jcds):
    """beforeinfoから場の水面を取得（P0: 公式応答遅延対策）。
    初回はwww・1Rのみ。200だがマーカー不足の時だけ2R/3R・host切替。
    ネットワーク失敗は場あたり最大2試行。最初の並列バッチ全滅なら打ち切る。"""
    def parse(raw_html):
        # 風向はタグ除去で消えるアイコンclassにあるため、生HTMLから先に取る
        wind_dir=wind_dir_from_icons(raw_html)
        h=html.unescape(raw_html)
        h=re.sub(r"<[^>]+>"," ",h); h=re.sub(r"\s+"," ",h).translate(FW)
        def num(pat):
            m=re.search(pat,h); return float(m.group(1)) if m else None
        wind=num(r"風速\s*(-?\d+(?:\.\d+)?)\s*m")
        if wind is None: wind=num(r"風\s*(-?\d+(?:\.\d+)?)\s*m")
        wave=num(r"波高\s*(-?\d+(?:\.\d+)?)\s*cm")
        if wave is None: wave=num(r"波\s*(-?\d+(?:\.\d+)?)\s*cm")
        temp=num(r"気温\s*(-?\d+(?:\.\d+)?)\s*[℃度]"); wtemp=num(r"水温\s*(-?\d+(?:\.\d+)?)\s*[℃度]")
        # 風速・波高（採点に効く）を重く数える。気温+水温だけで打ち切らない。
        score=(2 if wind is not None else 0)+(2 if wave is not None else 0)+sum(v is not None for v in (temp,wtemp))
        return score,h,wind,wave,temp,wtemp,wind_dir
    def one(jcd):
        best=None; net_fail=0
        routes=[("www.boatrace.jp",1),("www.boatrace.jp",2)]  # 朝対策: 最大2経路
        for idx,(host,rno) in enumerate(routes):
            if idx>0 and best is None:
                # 初回がネットワーク失敗: 再試行しない（2026-12-18負荷削減）。
                # 次回確認枠で巡回し直す方が遮断ペナルティを延ばさない。
                break
            try:
                raw=fetch(f"https://{host}/owpc/pc/race/beforeinfo?rno={rno}&jcd={jcd:02d}&hd={day:%Y%m%d}",
                          timeout=12,max_attempts=1)
            except BlockedError:
                raise
            except Exception:
                net_fail+=1
                if best is not None: break  # 取得済み(マーカー不足)なら追加で負荷をかけない
                if net_fail>=2: break
                continue
            got=parse(raw.decode("utf-8",errors="replace"))
            if best is None or got[0]>best[0]: best=got
            if best[0]>=4: break  # 風+波が取れたら終了
            if best[0]==0: break  # 値が全て空＝公式未公開。2R目も空なので叩かない
            # 200だがマーカー不足の時だけ次のrno/hostへ進む
        if best is None or best[0]<2:
            # 200でも風速・波高が無い＝水面未公開。取得成功と数えると
            # provisionalが誤って解除され再取得も止まる（2026-12-17朝に実測）。
            raise WaterNotPublished(f"jcd={jcd} score={best[0] if best else None}")
        _,h,wind,wave,temp,wtemp,wind_dir=best
        m=re.search(r"天候\s*[:：]?\s*(晴|曇り|曇|雨|雪)",h) or re.search(r"(晴|曇り|曇|雨|雪)",h)
        weather=m.group(1) if m else None
        if wind_dir is None:
            # 形式が変わってテキスト表示に戻った場合の保険（現行HTMLには無い）
            m=re.search(r"風向\s*[:：]?\s*(北東|南東|南西|北西|北|南|東|西)",h)
            wind_dir=m.group(1) if m else None
        return jcd,{"weather":weather,"wind_speed":wind,"wave_cm":wave,"temp":temp,
                    "water_temp":wtemp,"wind_dir":wind_dir}
    water={}
    WATER_STATS["notpub"]=0; WATER_STATS["failed"]=0
    jcds=list(jcds)
    _deadline=time.time()+150  # 水面全体で150秒上限、部分取得で返す
    for bi in range(0,len(jcds),1):  # 403対策: 直列
        if bi>0 and time.time()>_deadline:
            _diag_fail("water_deadline_abort"); break
        batch=jcds[bi:bi+1]; got=0; notpub=0
        ex=ThreadPoolExecutor(max_workers=1)  # 403対策: 直列
        try:
            futs={ex.submit(one,jcd):jcd for jcd in batch}
            for fut in as_completed(futs):
                jcd=futs[fut]
                try:
                    k,v=fut.result(); water[k]=v; got+=1
                except WaterNotPublished:
                    notpub+=1; WATER_STATS["notpub"]+=1  # 未公開は場ごとに違う。他場の取得を止めない
                except BlockedError:
                    raise
                except Exception as e:
                    WATER_STATS["failed"]+=1
                    print(f"water jcd={jcd} failed: {e}",file=sys.stderr)
        finally:
            ex.shutdown(wait=True,cancel_futures=True)
        if bi==0 and got==0 and notpub==0 and len(jcds)>len(batch):
            _diag_fail("water_batch_abort")
            print("water first batch all failed; abort remaining",file=sys.stderr)
            break
    return water

COMBO=r"([1-6])\s*[-－−]\s*([1-6])\s*[-－−]\s*([1-6])"
def _text(h):
    # HTMLエンティティ（&yen;等）を戻し、img alt（場名等）も拾ってからタグ除去
    h=html.unescape(h)
    h=re.sub(r'alt="([^"]*)"',r" \1 ",h)
    t=re.sub(r"<[^>]+>"," ",h)
    return re.sub(r"\s+"," ",t.translate(FW))

ODDS_DIAG={}
def parse_odds3t(h):
    """公式3連単オッズ表を {組番:オッズ} へ。表は頭1〜6の6列群×20行で、
    各群は(2着,3着,オッズ)。2着セルはrowspanで空欄になるため繰り越す。
    形式が想定と違う場合は空を返し、呼び出し側で未取得扱いにする。"""
    rows=[]
    for tr in re.findall(r"<tr[^>]*>(.*?)</tr>",h,re.S|re.I):
        cells=[re.sub(r"\s+"," ",_text(c)).strip()
               for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>",tr,re.S|re.I)]
        if len(cells) in (12,18): rows.append(cells)
    heads=None; out={}
    for cells in rows:
        if heads is None:
            cand=[cells[g*3] for g in range(6)] if len(cells)==18 else []
            if sorted(cand)==[str(i) for i in range(1,7)]:
                heads=[int(x) for x in cand]; second=[None]*6; continue
            # 実ページの見出し行はcolspanで18セルにならない。データ行
            # （オッズ列が数値）から始まったら頭は1〜6号艇順とみなす。
            if len(cells)==18 and all(re.fullmatch(r"[\d,]+(\.\d+)?|-",cells[g*3+2]) for g in range(6)):
                heads=[1,2,3,4,5,6]; second=[None]*6
            else:
                continue
        for g in range(6):
            if len(cells)==18:
                b2,b3,od=cells[g*3],cells[g*3+1],cells[g*3+2]
            else:  # 2着セルはrowspanで省略される行（3着・オッズのみ）
                b2,b3,od="",cells[g*2],cells[g*2+1]
            if b2 in "123456" and len(b2)==1: second[g]=int(b2)
            if second[g] is None or b3 not in "123456" or len(b3)!=1: continue
            combo=f"{heads[g]}-{second[g]}-{b3}"
            if len({heads[g],second[g],int(b3)})!=3: continue
            try:
                v=float(od.replace(",",""))
                # 先勝ち: ページ内の別表（人気順等）で上書きしない。異常値も弾く
                if 1<=v<=100000: out.setdefault(combo,v)
            except ValueError: pass  # '-'等（未発売/欠場）は入れない
    ODDS_DIAG.clear(); ODDS_DIAG.update(
        {"len":len(h),"rows18":len(rows),"parsed":len(out),
         "tr":len(re.findall(r"<tr",h,re.I)),
         "sample":rows[0][:6] if rows else _text(h)[:120]})
    # 本表は見出し+20行前後。欠場1艇で有効60通り・2艇で24通りまで減るため
    # 100通り閾値だと欠場レースで常に未取得になる。行数で本表らしさを担保し、
    # 通り数は2艇欠場（24通り）まで許容する。未発売（全'-'）は0通りで弾く。
    if not (18<=len(rows)<=25): return {}
    return out if len(out)>=24 else {}

def fetch_odds(day, targets):
    """{(jcd,race):{組番:オッズ}} と失敗集合。既存fetch規律どおり
    直列・timeout15・再試行なし（403はBlockedErrorでサーキットへ）。"""
    out={}; failed=set(); blocked=[]
    def one(item):
        jcd,race=item
        raw=fetch(f"https://www.boatrace.jp/owpc/pc/race/odds3t?rno={race}&jcd={jcd:02d}&hd={day:%Y%m%d}",
                  timeout=15,max_attempts=1)
        odds=parse_odds3t(raw.decode("utf-8",errors="replace"))
        if not odds: raise RuntimeError(f"odds parse0 jcd={jcd} r={race} diag={ODDS_DIAG}")
        return item,odds
    ex=ThreadPoolExecutor(max_workers=1)  # 403対策: 直列
    try:
        futs={ex.submit(one,item):item for item in targets}
        for fut in as_completed(futs):
            item=futs[fut]
            try:
                k,v=fut.result(); out[k]=v
            except BlockedError as e:
                blocked.append(e); failed.add(item)
            except Exception as e:
                failed.add(item); ODDS_DIAG["err"]=str(e)[:300]
                print(f"odds jcd={item[0]} r={item[1]} failed: {e}",file=sys.stderr)
    finally:
        ex.shutdown(wait=True,cancel_futures=True)
    # 403でも成功済みレースのオッズは捨てない。遮断は呼び出し側で
    # オッズ専用に処理する（例外で全滅させない）。
    return out,failed,bool(blocked)

def parse_pay_list(raw_html):
    """払戻金一覧ページを {(jcd,race):(combo,payout)} へ。

    実ページ形式（2026-12-20実測）: 表ごとに最大5場が横並びで、場名は
    img alt、組番は「2 1 5」の空白区切り（ハイフン無し）、払戻は &yen;3,420。
    旧パーサはタグ除去後のテキストを場名で分割しハイフン組番を探していたため
    常に0件で、個別探針1件/15分だけが反映される飛び飛び表示になっていた。
    表・行・セル単位で読む。
    """
    out={}
    name2jcd={n:j for j,n in VENUES.items()}
    def cell_text(c):
        c=html.unescape(c)
        c=re.sub(r"<[^>]+>"," ",c)
        return re.sub(r"\s+"," ",c.translate(FW)).strip()
    for table in re.findall(r"<table[^>]*>(.*?)</table>",raw_html,re.S|re.I):
        rows=re.findall(r"<tr[^>]*>(.*?)</tr>",table,re.S|re.I)
        if len(rows)<3: continue
        # 先頭行の img alt が場名（列順）。alt無し表は払戻表ではない。
        venues=[]
        for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>",rows[0],re.S|re.I):
            m=re.search(r'alt="([^"]*)"',c)
            if m and m.group(1).strip() in name2jcd:
                venues.append(name2jcd[m.group(1).strip()])
        if not venues: continue
        for row in rows[1:]:
            cells=[cell_text(c) for c in
                   re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>",row,re.S|re.I)]
            if not cells: continue
            m=re.fullmatch(r"(\d{1,2})R",cells[0])
            if not m: continue
            race=int(m.group(1))
            if not 1<=race<=12: continue
            for vi,jcd in enumerate(venues):
                base=1+vi*3
                if base+1>=len(cells): break
                combo_txt,pay_txt=cells[base],cells[base+1]
                if re.search(r"中止|不成立|返還",combo_txt):
                    out.setdefault((jcd,race),("VOID",0)); continue
                cm=re.fullmatch(r"([1-6])\s+([1-6])\s+([1-6])",combo_txt)
                pm=re.search(r"[¥￥]\s*([\d,]+)",pay_txt)
                if not cm or not pm: continue  # 未確定セルは締切時刻表示
                boats=(cm.group(1),cm.group(2),cm.group(3))
                payout=int(pm.group(1).replace(",",""))
                if len(set(boats))!=3 or payout<70: continue
                out.setdefault((jcd,race),("-".join(boats),payout))
    return out

def fetch_results(day, wanted=()):
    """払戻 {(jcd,race):(combo,payout)}。一覧→個別結果ページの順で堅牢に。"""
    out={}
    if not wanted:
        return out  # 朝対策: 締切+10分過ぎレースが無ければ払戻取得しない
    for url in (f"https://www.boatrace.jp/owpc/pc/race/pay?hd={day:%Y%m%d}",):
        try:
            raw=fetch(url,timeout=15,max_attempts=1).decode("utf-8",errors="replace")
        except BlockedError:
            raise
        except Exception as e:
            print(f"pay fetch failed {url}: {e}",file=sys.stderr); continue
        out=parse_pay_list(raw)
        print(f"pay list {url} -> {len(out)}",file=sys.stderr)
        if out: break
        print(f"pay parse 0 sample: {_text(raw)[:1000]}",file=sys.stderr)
    # 個別結果ページ（raceresult）で未取得分を補完: 「3連単 3 - 1 - 4 ¥14,150」形式。
    # 直列だと未確定レースが多い朝に数分〜十数分かかるため並列化する。
    # 一覧で取れた回は個別を叩かない（未掲載分は次回一覧で拾う）。一覧parse0の時だけ1件探針。
    missing=[] if out else [(jcd,race) for jcd,race in wanted if (jcd,race) not in out][:1]
    def one(item):
        jcd,race=item
        text=_text(fetch(f"https://www.boatrace.jp/owpc/pc/race/raceresult?rno={race}&jcd={jcd:02d}&hd={day:%Y%m%d}",timeout=15,max_attempts=1).decode("utf-8",errors="replace"))
        if re.search(r"(レース)?中止|不成立|全艇返還|返還金",text) and not re.search(r"3\s*連\s*単",text):
            return item,("VOID",0)  # 中止/返還は対象外として確定させ、無限再取得を止める
        m=re.search(r"3\s*連\s*単.{0,20}?"+COMBO+r"\s*[¥￥]?\s*([\d,]{3,})",text)
        if not m or len({m.group(1),m.group(2),m.group(3)})!=3 or int(m.group(4).replace(",",""))<70:
            print(f"raceresult parse0 jcd={jcd} r={race} sample:{text[:400]}",file=sys.stderr)
            return item,None
        return item,(f"{m.group(1)}-{m.group(2)}-{m.group(3)}",
                     int(m.group(4).replace(",","")))
    ex=ThreadPoolExecutor(max_workers=1)  # 403対策: 直列  # 403対策: 並列2
    try:
        futs={ex.submit(one,item):item for item in missing}
        for fut in as_completed(futs):
            item=futs[fut]
            try:
                k,v=fut.result()
                if v: out[k]=v
            except BlockedError:
                raise
            except Exception as e:
                print(f"raceresult jcd={item[0]} r={item[1]} failed: {e}",file=sys.stderr)
    finally:
        ex.shutdown(wait=True,cancel_futures=True)
    return out

def day_stats(races):
    done=[r for r in races if r.get("result") and r.get("result")!="VOID"]
    hits=sum(1 for r in done if r.get("hit"))
    stake=len(done)*600
    payout=sum(r.get("payout") or 0 for r in done if r.get("hit"))
    return {"races":len(races),"done":len(done),"hits":hits,"stake":stake,
            "payout":payout,"rec":(100*payout/stake if stake else 0),
            "ana_hits":sum(1 for r in done if r.get("ana_hit")),
            "oana_hits":sum(1 for r in done if r.get("oana_hit"))}

def snapshot(state):
    # 履歴は直近14日分に制限（state肥大→checkout/commit遅延防止）
    h=state.get("history") or {}
    if len(h)>14:
        for k in sorted(h)[:-14]: h.pop(k,None)
        state["history"]=h
    """当日分を履歴へ保存。deepcopyで当日リストと参照を共有しない。"""
    if not state.get("date") or not state.get("races"): return
    hist=state.setdefault("history",{})
    prev=hist.get(state["date"],{})
    hist[state["date"]]={"races":copy.deepcopy(state["races"]),
                         "venues":list(state.get("venues",[])),
                         "water":copy.deepcopy(state.get("water",{})),
                         "updated_at":state.get("updated_at",""),
                         "model_version":state.get("model_version"),
                         "provisional":bool(state.get("provisional")),
                         "finalize_tries":prev.get("finalize_tries",0)}

def _atomic_write(path, text):
    path.parent.mkdir(parents=True,exist_ok=True)
    fd,tmp=tempfile.mkstemp(dir=str(path.parent),prefix=path.name+".",suffix=".tmp")
    try:
        with os.fdopen(fd,"w",encoding="utf-8") as f:
            f.write(text); f.flush(); os.fsync(f.fileno())
        os.replace(tmp,path)
    except BaseException:
        try: os.unlink(tmp)
        except OSError: pass
        raise

def write_checkpoint(state, now):
    """state/indexを原子的に書く。render失敗でもstateは残し、indexは前回を壊さない。"""
    snapshot(state)
    state["generated_at"]=now.strftime("%Y-%m-%d %H:%M")  # 生成時刻（取得時刻updated_atと分離）
    try:
        html_text=render(state,now)
    except Exception as e:
        print(f"render failed (index kept): {e!r}",file=sys.stderr); html_text=None
    _atomic_write(ROOT/"data/state.json",json.dumps(state,ensure_ascii=False,indent=1))
    try:  # 破損時の復旧用に直近正常stateを1世代保持
        _atomic_write(ROOT/"data/state.json.bak",json.dumps(state,ensure_ascii=False,indent=1))
    except Exception as e:
        print(f"state backup failed: {e!r}",file=sys.stderr)
    if html_text is not None:
        _atomic_write(ROOT/"index.html",html_text)

_PERF_DEFAULT={"races":0,"stake":0,"payout":0,"hits":0,"virtual":0,
               "ana_races":0,"ana_hits":0,"ana_payout":0,
               "oana_races":0,"oana_hits":0,"oana_payout":0,
               "ana2_races":0,"ana2_hits":0,"ana2_payout":0,
               "oana2_races":0,"oana2_hits":0,"oana2_payout":0}
def normalize_state(state):
    if not isinstance(state,dict): state={}
    perf=state.get("performance") if isinstance(state.get("performance"),dict) else {}
    state["performance"]={**_PERF_DEFAULT,**{k:(v if isinstance(v,(int,float)) and math.isfinite(v) else 0)
                                              for k,v in perf.items()}}
    state["venues"]=sorted({int(v) for v in state.get("venues",[])
                             if str(v).isdigit() and 1<=int(v)<=24})
    if not isinstance(state.get("races"),list): state["races"]=[]
    if not isinstance(state.get("water"),dict): state["water"]={}
    if not isinstance(state.get("history"),dict): state["history"]={}
    if not isinstance(state.get("perf_ledger"),dict): state["perf_ledger"]={}
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2} \d{2}:\d{2}",str(state.get("updated_at",""))):
        state["updated_at"]="2000-01-01 00:00"
    for r in state["races"]:
        if isinstance(r,dict) and isinstance(r.get("deadline"),str):
            m=re.fullmatch(r"(\d{1,2}):(\d{2})",r["deadline"])
            if m: r["deadline"]=f"{int(m.group(1)):02d}:{m.group(2)}"
    return state

def load_state():
    for name in ("data/state.json","data/state.json.bak"):
        try:
            return normalize_state(json.loads((ROOT/name).read_text()))
        except Exception as e:
            print(f"state load failed {name}: {e!r}",file=sys.stderr)
    return normalize_state({})  # 両方壊れても空骨格で当日生成から復旧する

def _race_contrib(r):
    if not r.get("result"): return None
    if r["result"]=="VOID":
        return {"races":0,"stake":0,"payout":0,"hits":0,"virtual":0,
                "ana_races":0,"ana_hits":0,"ana_payout":0,
                "oana_races":0,"oana_hits":0,"oana_payout":0,
                "ana2_races":0,"ana2_hits":0,"ana2_payout":0,
                "oana2_races":0,"oana2_hits":0,"oana2_payout":0}
    payout=int(r.get("payout") or 0)
    c={"races":1,"stake":600,"payout":payout if r.get("hit") else 0,
       "hits":1 if r.get("hit") else 0,"virtual":1}
    for key in ("ana","oana"):
        shown=1 if r.get(key) else 0
        # 新基準（案A 2026-12-16〜）はオッズ確認済みの表示だけを別集計。
        # 旧基準カウンタには新基準分を入れない（二重計上で「旧基準
        # （変更日前）」表示と食い違うため）。過去確定分は書き換えない。
        od=r.get(key+"_odds")
        new=1 if shown and isinstance(od,(int,float)) and \
            (20<=od<100 if key=="ana" else od>=100) else 0
        old_shown=shown and not new
        c[key+"_races"]=1 if old_shown else 0
        c[key+"_hits"]=1 if old_shown and r.get(key+"_hit") else 0
        c[key+"_payout"]=payout if old_shown and r.get(key+"_hit") else 0
        c[key+"2_races"]=new
        c[key+"2_hits"]=1 if new and r.get(key+"_hit") else 0
        c[key+"2_payout"]=payout if new and r.get(key+"_hit") else 0
    return c

def count_perf(state, date_str, races):
    """実績をレース単位台帳で加算。二重加算なし・部分確定可・訂正は差分調整。
    旧方式(perf_counted_dates)で加算済みの日は台帳へ種付けだけして再加算しない。"""
    ledger=state.setdefault("perf_ledger",{})
    legacy=set(state.get("perf_counted_dates") or [])
    if state.get("perf_counted_date"): legacy.add(state["perf_counted_date"])
    p=state["performance"]; changed=0
    for r in races:
        contrib=_race_contrib(r)
        if contrib is None: continue
        key=f"{date_str}:{r.get('jcd')}:{r.get('race_no')}"
        old=ledger.get(key)
        if old is None and date_str in legacy and not any(k.startswith(date_str+":") for k in ledger):
            ledger[key]=contrib; continue  # 旧加算済み分（合計には既に入っている）
        if old==contrib: continue
        for k,v in contrib.items():
            p[k]=p.get(k,0)+v-(old.get(k,0) if isinstance(old,dict) else 0)
        ledger[key]=contrib; changed+=1
    # 台帳は直近90日分だけ保持
    dates=sorted({k.split(":")[0] for k in ledger})
    if len(dates)>90:
        drop=set(dates[:-90])
        state["perf_ledger"]={k:v for k,v in ledger.items() if k.split(":")[0] not in drop}
    if races and all(r.get("result") for r in races):
        state["perf_counted_date"]=date_str
        state["perf_counted_dates"]=sorted(legacy|{date_str})[-90:]
    return changed

def score_entries(model, entries, water):
    scored=[]
    for e in entries:
        w=water.get(e["jcd"],{}) if water else {}
        try:
            tickets,conf,ana,oana,ana_tags,oana_tags,in_lose,labels,extras=model.tickets(
                e["venue"],w.get("wind_dir"),w.get("wind_speed"),w.get("wave_cm"),e["racers"])
        except Exception as ex:
            print(f"score skip jcd={e.get('jcd')} r={e.get('race_no')}: {ex!r}",file=sys.stderr)
            continue
        if not math.isfinite(conf): continue
        scored.append({**{k:e[k] for k in ("jcd","venue","race_no","title","deadline")},
                       "confidence":conf,"tickets":tickets,"ana":None,"oana":None,
                       "ana_tags":[],"oana_tags":[],"in_lose":in_lose,"labels":labels,**extras,
                       "result":None,"payout":None,"hit":None,
                       "ana_hit":None,"oana_hit":None})
    scored.sort(key=lambda x:(-x["confidence"],x["deadline"] or "99:99",x["jcd"],x["race_no"]))
    top=scored[:max(1,len(scored)//4)]
    top.sort(key=lambda x:x["deadline"] or "99:99")
    return top

def main():
    now=datetime.now(JST)
    if os.environ.get("FORCE_NOW"):
        now=datetime.strptime(os.environ["FORCE_NOW"],"%Y-%m-%d %H:%M").replace(tzinfo=JST)
    day=now.date(); _t_start=time.time()
    if os.environ.get("FORCE_DATE"):
        day=datetime.strptime(os.environ["FORCE_DATE"],"%Y-%m-%d").date()
    # 同一checkoutでの二重実行を止める（workflow concurrencyの二重防御）。
    _lock_f=None
    if fcntl is not None:
        try:
            (ROOT/"data").mkdir(parents=True,exist_ok=True)
            _lock_f=open(ROOT/"data/.generate.lock","w")
            fcntl.flock(_lock_f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except OSError:
            print("another generate is running; skip"); return
    state=load_state()
    try:
        params=json.loads((ROOT/"data/model_params.json").read_text())
    except Exception as e:
        print(f"model_params load failed, defaults used: {e!r}",file=sys.stderr); params={}
    model=Model(params)
    log=[]
    # 403サーキットブレーカー: 遮断中はboatrace.jpへ一切投げず、ペナルティ満了を待つ。
    # 遮断のたびに待機を60→120→240分へ倍化(state保持)。成功では戻さず日付変更でリセット。
    def _until(key):
        try: return datetime.strptime(state[key],"%Y-%m-%d %H:%M").replace(tzinfo=JST)
        except Exception: return None
    def circuit_open():
        # 開始時固定にしない: 同一実行内で403を受けたら以降の水面/払戻も止める
        u=_until("blocked_until"); return bool(u and now<u)
    def mbrace_open():
        u=_until("mbrace_blocked_until"); return bool(u and now<u)
    def note_blocked(where,exc=None):
        mins=min(240,max(60,int(state.get("block_backoff_min") or 60)))
        ra=getattr(exc,"retry_after",None)
        if ra: mins=max(mins,min(240,int(ra/60)+1))
        state["blocked_until"]=(now+timedelta(minutes=mins)).strftime("%Y-%m-%d %H:%M")
        state["block_backoff_min"]=min(240,mins*2)
        log.append(f"403/429遮断({where}) {mins}分間boatrace.jp取得を停止し前回値保持")
    def note_mbrace_blocked(where):
        mins=min(360,int(state.get("mbrace_backoff_min") or 60))
        state["mbrace_blocked_until"]=(now+timedelta(minutes=mins)).strftime("%Y-%m-%d %H:%M")
        state["mbrace_backoff_min"]=min(360,mins*2)
        log.append(f"mbrace遮断({where}) {mins}分間Bファイル取得を停止")
    def note_success():
        # 成功で待機を即リセットしない（同日内の再遮断は60→120→240分へ倍化）。
        # リセットは日付変更時のみ（下のsnapshot箇所）。
        state.pop("blocked_until",None)
    attempted=False; actual_fetch=False; water_attempted=False
    def water_confirmed(water):
        """水面取得結果の扱い。未公開(200・値なし)は公式確認できた扱いにし、
        fetch_ok=false・警告・updated_at凍結を起こさない。暫定表示は残す。
        ネットワーク失敗が混ざる回は従来どおり失敗として扱う。"""
        nonlocal actual_fetch
        if water:
            actual_fetch=True; note_success()
            if WATER_STATS["notpub"]>0:
                _wm=20 if now.hour*60+now.minute<=570 else 120
                state["water_next_try_at"]=(now+timedelta(minutes=_wm)).strftime("%Y-%m-%d %H:%M")
                log.append(f"水面一部未公開（{WATER_STATS['notpub']}場）次回確認{_wm}分後")
            else:
                state.pop("water_next_try_at",None)
        elif WATER_STATS["notpub"]>0 and WATER_STATS["failed"]==0:
            actual_fetch=True; note_success()
            mins=20 if now.hour*60+now.minute<=570 else 120
            state["water_next_try_at"]=(now+timedelta(minutes=mins)).strftime("%Y-%m-%d %H:%M")
            log.append(f"水面プローブ未公開（{WATER_STATS['notpub']}場分）次回確認{mins}分後")
    def any_deadline_passed(races):
        # 締切を過ぎたレースがある状態で再採点すると後出しになるため禁止する
        for r in races or []:
            d=r.get("deadline")
            try:
                hh,mm=map(int,str(d).split(":"))
            except Exception:
                continue
            if now>=now.replace(hour=hh,minute=mm,second=0,microsecond=0): return True
        return False
    # 日付が変わる前に前日分を履歴へ退避
    if state.get("date") and state.get("date")!=str(day):
        snapshot(state); state["block_backoff_min"]=60
    # 2026-12-18修正の初回だけ遮断を解除して小さいプローブで回復確認する。
    # 遮断の原因は水面未公開時に13場全取得を繰り返したこと（下の3場上限で解消）。
    # 解除後の初回取得は最大3場・403なら1件目で止まるため、再遮断しても負荷は小さい。
    if state.get("water_probe_fix")!="2026-12-18a":
        state["water_probe_fix"]="2026-12-18a"
        if state.pop("blocked_until",None):
            state["block_backoff_min"]=60
            state.pop("water_next_try_at",None)
            log.append("水面プローブ修正に伴い遮断を解除し3場プローブで回復確認")
    # 【v6層1】前夜プリ生成分の昇格: ネットワーク無しで当日ページを即成立させる。
    # 水面・払戻の取得が朝に失敗/遅延しても、当日分表示だけは既に公開済みになる。
    promoted=False
    nd=state.get("next_day") or {}
    if state.get("date")!=str(day) and nd.get("date")==str(day) and nd.get("races"):
        state["date"]=str(day); state["races"]=nd["races"]
        state["venues"]=nd.get("venues",[]); state["water"]={}
        state.pop("water_updated_at",None)
        state["provisional"]=True; state["entries_cache"]=nd.get("entries",[])
        state["model_version"]=nd.get("model_version")
        state["entries_complete"]=entries_complete(nd.get("entries",[]))
        state["fetch_ok"]=True; state["updated_at"]=now.strftime("%Y-%m-%d %H:%M")
        log.append(f"前夜プリ生成分を昇格 {len(nd['races'])}レース（水面は後付け）")
        promoted=True
        write_checkpoint(state,now)  # enrich前に公開可能な状態を確定
    # 【v6層1b】翌日プリ生成: 18時以降〜翌6時、60分に1回だけBファイルを1候補ずつ試す。
    # 失敗しても通常生成は止めない。mbrace 403は専用ブレーカーで翌朝まで叩かない。
    tomorrow=day+timedelta(days=1)
    _nd=state.get("next_day") or {}
    # 翌日情報は通常18時/サマー20時/ナイター22時頃に順次出る。22時以降に一度だけ
    # 取り直してナイター場の欠けを埋める（18時版で固定しない）。
    _need_next=(_nd.get("date")!=str(tomorrow)
                or (now.hour>=22 and str(_nd.get("prepared_at",""))[11:13] not in ("22","23"))
                or (now.hour>=22 and not entries_complete(_nd.get("entries",[]))))
    if now.hour>=18 and _need_next:
        last_try=state.get("next_try_at")
        due=True
        try: due=(now-datetime.strptime(last_try,"%Y-%m-%d %H:%M").replace(tzinfo=JST))>=timedelta(minutes=60)
        except Exception: due=True
        mb=state.get("mbrace_blocked_until")
        try: due=due and not (mb and now<datetime.strptime(mb,"%Y-%m-%d %H:%M").replace(tzinfo=JST))
        except Exception: pass
        if due:
            state["next_try_at"]=now.strftime("%Y-%m-%d %H:%M")
            try:
                ent=fetch_entries(tomorrow)
                state["next_day"]={"date":str(tomorrow),"races":score_entries(model,ent,{}),
                    "model_version":MODEL_VERSION,
                    "venues":sorted({e['jcd'] for e in ent}),"entries":ent,
                    "complete":entries_complete(ent),
                    "prepared_at":now.strftime("%Y-%m-%d %H:%M")}
                state.pop("mbrace_blocked_until",None); state["mbrace_backoff_min"]=60
                log.append(f"翌日プリ生成完了 {tomorrow} {len(ent)}レース complete={entries_complete(ent)}")
            except BlockedError:
                note_mbrace_blocked("翌日プリ生成")
            except Exception as e:
                log.append(f"翌日プリ生成は未公開/失敗（次回再試行）: {type(e).__name__}")
            write_checkpoint(state,now)
    # 当日分レース（自信度上位）が無ければBファイルから生成
    if state.get("date")!=str(day) or not state.get("races"):
        entries=[]
        if mbrace_open():
            log.append("mbrace遮断中のため当日Bファイル取得を停止（前回値保持）")
        else:
            attempted=True
            try:
                entries=fetch_entries(day); actual_fetch=True
                state.pop("mbrace_blocked_until",None); state["mbrace_backoff_min"]=60
                log.append(f"Bファイル取得 {len(entries)}レース complete={entries_complete(entries)}")
            except BlockedError:
                note_mbrace_blocked("当日Bファイル")
            except Exception as e:
                log.append(f"Bファイル取得失敗: {type(e).__name__}: {e!r}")
        if not entries and state.get("date")!=str(day):
            # 新しい日の出走表が取れない間は前日のレースを残さない。
            # 残すと当日の払戻が前日のレースに誤って付き、実績も壊れる。
            # dateは前日のままにして次回実行で再取得を試みる。
            state["races"]=[]; state["venues"]=[]; state["water"]={}
        if entries:
            # 先に水面なしで当日ページを確定・チェックポイント（朝の公開を水面に依存させない）
            state["date"]=str(day); state["races"]=score_entries(model,entries,{}); state["model_version"]=MODEL_VERSION
            state["venues"]=sorted({e["jcd"] for e in entries})
            state["water"]={}; state["provisional"]=True; state["entries_cache"]=entries
            state["entries_complete"]=entries_complete(entries)
            state["fetch_ok"]=True; state["updated_at"]=now.strftime("%Y-%m-%d %H:%M")
            write_checkpoint(state,now)
            _d0=diag_snapshot(); water_attempted=True
            if not circuit_open(): attempted=True
            try:
                water={} if circuit_open() else fetch_water(day,state["venues"][:3])
                if not circuit_open(): water_confirmed(water)
            except BlockedError as _be:
                water={}; note_blocked("水面",_be)
            log.append(diag_line("水面",_d0))
            if water:
                state["water"]={str(k):v for k,v in water.items()}
                state["water_updated_at"]=now.strftime("%Y-%m-%d %H:%M")
                # 水面込みで再採点（締切前のみ・結果未確定の朝想定）
                if not any(r.get("result") for r in state["races"]):
                    state["races"]=score_entries(model,entries,water); state["model_version"]=MODEL_VERSION
                    state["provisional"]=False
            write_checkpoint(state,now)
    # モデル版不一致の当日分は再採点する（前夜プリ生成が旧係数のまま昇格した場合）。
    # 結果確定前・締切前のみ。entries_cache が無ければ表示側の旧換算で凌ぐ。
    if (state.get("date")==str(day) and state.get("races")
            and state.get("model_version")!=MODEL_VERSION
            and state.get("entries_cache")
            and not any(r.get("result") for r in state["races"])
            and not any_deadline_passed(state["races"])):
        wmap={int(k):v for k,v in (state.get("water") or {}).items()}
        state["races"]=score_entries(model,state["entries_cache"],wmap)
        state["model_version"]=MODEL_VERSION
        state["provisional"]=not bool(wmap)
        log.append(f"モデル版不一致のため再採点（{MODEL_VERSION}）")
        write_checkpoint(state,now)
    # 部分Bファイルのトップアップ: 場/レースが欠けたまま当日固定しない。
    # 結果確定前・12時まで・60分間隔でだけ再取得し、増えた場合のみ再採点する。
    if (state.get("date")==str(day) and state.get("races")
            and not state.get("entries_complete",True) and now.hour<12
            and not any(r.get("result") for r in state["races"])
            and not any_deadline_passed(state["races"]) and not mbrace_open()):
        _lt=_until("topup_try_at")
        if _lt is None or now-_lt>=timedelta(minutes=60):
            state["topup_try_at"]=now.strftime("%Y-%m-%d %H:%M"); attempted=True
            try:
                ent=fetch_entries(day); actual_fetch=True
                if len(ent)>len(state.get("entries_cache") or []):
                    wmap={int(k):v for k,v in (state.get("water") or {}).items()}
                    state["entries_cache"]=ent
                    state["venues"]=sorted({e["jcd"] for e in ent})
                    state["races"]=score_entries(model,ent,wmap); state["model_version"]=MODEL_VERSION
                    state["provisional"]=not bool(wmap)
                    log.append(f"Bファイルトップアップ {len(ent)}レース")
                state["entries_complete"]=entries_complete(ent)
            except BlockedError:
                note_mbrace_blocked("トップアップ")
            except Exception as e:
                log.append(f"トップアップ失敗: {type(e).__name__}")
    # 水面更新（当日分がある場合も毎回）。部分取得で取れた場だけ差し替え、
    # 取れなかった場の前回値を消さない。
    # 空の水面（全項目None）が残っていたら除去し、暫定表示に戻す。
    # 残すと40分鮮度キャッシュで再取得が止まり、水面込み再採点もされない。
    _w=state.get("water") or {}
    _valid={k:v for k,v in _w.items() if isinstance(v,dict)
            and (v.get("wind_speed") is not None or v.get("wave_cm") is not None)}
    if len(_valid)!=len(_w):
        state["water"]=_valid
        if not _valid:
            state.pop("water_updated_at",None)
            if state.get("date")==str(day):
                state["provisional"]=True
        log.append(f"空の水面データを除去 {len(_w)-len(_valid)}場")
    if (state.get("date")==str(day) and state.get("venues") and state.get("races")
            and len(state.get("water") or {})<len(state.get("venues") or [])
            and not state.get("provisional")
            and now.hour*60+now.minute<=570
            and not any(r.get("result") for r in state["races"])):
        state["provisional"]=True
        log.append("水面未取得のため暫定表示に戻す")
    # 再採点期限(09:30)を過ぎたら暫定表示は終了する（これ以上買い目は変わらない）
    if state.get("provisional") and now.hour*60+now.minute>570:
        state["provisional"]=False
        log.append("再採点期限を過ぎたため暫定表示を終了")
    water_ok=0
    if state.get("venues"):
        # 負荷軽減（2026-12-17遮断対策）: 水面は180分以内の取得値を使い、
        # 一部未取得でも全場を取り直さず欠けた場だけ取得する。
        # 旧仕様は12/13場のまま毎15分13場全取得となり遮断を招いた。
        wu=state.get("water_updated_at")
        _have={int(k) for k in (state.get("water") or {})}
        _missing=[j for j in state["venues"] if j not in _have]
        _wage=None
        try:
            _wage=(now-datetime.strptime(wu,"%Y-%m-%d %H:%M").replace(tzinfo=JST)).total_seconds()/60
        except Exception:
            _wage=None
        fresh_water=(not _missing and _have and (_wage is not None and _wage<180 or now.hour*60+now.minute>570))  # 09:30以降は全場揃っていれば再取得しない
        # 2026-12-18遮断対策: 水面取得は1生成あたり最大3場を巡回する。
        # 旧仕様は水面0場（全場未公開）の間だけ13場全取得になり、15分ごとに
        # 13リクエストを繰り返して06:30に403遮断を招いた。欠け場のみ・巡回で
        # 全場を数生成かけて確認し、公開済みの場から順に取り込む。
        _pool=_missing if _missing else list(state["venues"])
        _cur=int(state.get("water_probe_cursor") or 0)%len(_pool) if _pool else 0
        _rot=_pool[_cur:]+_pool[:_cur]
        _targets=_rot[:3] if now.hour*60+now.minute<=570 else _rot[:1]  # 09:30以降の欠け場確認は1場/回
        if fresh_water:
            water_ok=len(state["venues"])
            log.append("水面は180分以内の取得値を使用（公式取得は不要）")
        elif water_attempted:
            log.append("水面は同一実行内で取得済みのため再取得しない")
        elif (_missing and state.get("water_next_try_at")
              and _until("water_next_try_at") and now<_until("water_next_try_at")):
            log.append(f"水面欠け{len(_missing)}場は次回確認({state['water_next_try_at']})まで待機")
        else:
            _d0=diag_snapshot(); water_attempted=True
            state["water_probe_cursor"]=_cur+len(_targets)
            if not circuit_open(): attempted=True
            try:
                water={} if circuit_open() else fetch_water(day,_targets)
                if not circuit_open(): water_confirmed(water)
            except BlockedError as _be:
                water={}; note_blocked("水面",_be)
            if len(state.get("water") or {})+len(water)<len(state["venues"]):
                # 欠け場の巡回プローブは朝20分・09:30以降60分空ける
                # （夜場の水面は午後に公開されるため午前中の頻回確認は無駄打ち。
                # water_confirmedが未公開確認時に設定した時刻を上書きしない）
                _nt=_until("water_next_try_at")
                if _nt is None or _nt<now:
                    _wm2=20 if now.hour*60+now.minute<=570 else 120
                    state["water_next_try_at"]=(now+timedelta(minutes=_wm2)).strftime("%Y-%m-%d %H:%M")
            log.append(diag_line("水面",_d0))
            water_ok=len(water)
            merged=dict(state.get("water") or {})
            merged.update({str(k):v for k,v in water.items()})
            state["water"]=merged
            if water: state["water_updated_at"]=now.strftime("%Y-%m-%d %H:%M")
            log.append(f"水面取得 {len(water)}/{len(state['venues'])}場")
            # 昇格直後（水面なし採点）は、水面が取れた最初の回に再採点する。
            # ただし結果確定後・昼以降の再採点は買い目が変わるためしない（09:30まで）。
            if (water and state.get("provisional")
                    and now.hour*60+now.minute<=570
                    and not any(r.get("result") for r in state.get("races",[]))
                    and not any_deadline_passed(state.get("races",[]))):
                # entries_cacheが消えていてもBファイルを取り直して再採点する
                _ent=state.get("entries_cache") or []
                if not _ent and not mbrace_open():
                    try:
                        _ent=fetch_entries(day); actual_fetch=True
                        state["entries_cache"]=_ent
                    except BlockedError:
                        note_mbrace_blocked("水面再採点")
                    except Exception as e:
                        log.append(f"水面再採点用Bファイル取得失敗: {type(e).__name__}")
                if _ent:
                    wmap={int(k):v for k,v in state["water"].items()}
                    state["races"]=score_entries(model,_ent,wmap); state["model_version"]=MODEL_VERSION
                    # 全場そろうまでは暫定のまま。水面が増えた回に再採点し直す。
                    state["provisional"]=len(state["water"])<len(state.get("venues") or [])
                    log.append(f"水面込みで再採点完了（{len(state['water'])}/{len(state.get('venues') or [])}場）")
    # 穴・大穴の後付け（導入日など当日カードに無い場合）。
    # 結果確定後・締切後のレースには付けない（後出しで仮想記録を盛らないため）。
    def before_deadline(r):
        d=r.get("deadline")
        if not d: return False
        try:
            hh,mm=map(int,d.split(":"))
        except Exception:
            return False
        return now < now.replace(hour=hh,minute=mm,second=0,microsecond=0)
    missing_ana=[r for r in state.get("races",[])
                 if state.get("date")==str(day) and ("ana_cands" not in r or "oana_cands" not in r or r.get("in_lose") is None or r.get("win_prob") is None)
                 and not r.get("result") and before_deadline(r)]
    _ab=_until("ana_backfill_try_at")
    if missing_ana and (_ab is None or now-_ab>=timedelta(minutes=60)):
        state["ana_backfill_try_at"]=now.strftime("%Y-%m-%d %H:%M")
        try:
            # entries_cacheがあれば再取得しない。mbrace遮断中も叩かない。
            entries=state.get("entries_cache") or []
            if not entries and mbrace_open():
                raise RuntimeError("mbrace遮断中のため後付け取得を停止")
            if not entries:
                attempted=True; entries=fetch_entries(day); actual_fetch=True
                state["entries_cache"]=entries
            by_key={(e["jcd"],e["race_no"]):e for e in entries}
            filled=0
            for r in missing_ana:
                e=by_key.get((r["jcd"],r["race_no"]))
                if not e: continue
                w=(state.get("water") or {}).get(str(r["jcd"]),{})
                _,_,ana,oana,ana_tags,oana_tags,in_lose,labels,extras=model.tickets(
                    r["venue"],w.get("wind_dir"),w.get("wind_speed"),
                    w.get("wave_cm"),e["racers"],exclude=r.get("tickets",[]))
                if "ana_cands" not in r: r["ana_cands"]=extras.get("ana_cands") or []
                if "oana_cands" not in r: r["oana_cands"]=extras.get("oana_cands") or []
                r["in_lose"],r["labels"]=in_lose,labels
                for _k in ("win_prob","are_band","danger","breakeven"): r[_k]=extras.get(_k)
                filled+=1
            log.append(f"穴・大穴後付け {filled}/{len(missing_ana)}レース")
        except BlockedError:
            note_mbrace_blocked("穴・大穴後付け")
        except Exception as e:
            log.append(f"穴・大穴後付け失敗: {type(e).__name__}: {e!r}")
    # 結果反映（当日のレースにだけ付ける）
    def result_due(r):
        # 締切直後のレースを個別結果ページへ問い合わせても払戻はまだ無い。
        # 朝に未確定42件を全件取得して実行が15分枠を超えるのを防ぐ。
        d=r.get("deadline")
        if not d: return True
        try:
            hh,mm=map(int,d.split(":"))
        except Exception:
            return True
        return now >= now.replace(hour=hh,minute=mm,second=0,microsecond=0)+timedelta(minutes=10)
    wanted=[(r["jcd"],r["race_no"]) for r in state.get("races",[])
            if not r.get("result") and result_due(r)]
    # 個別結果5件枠を先頭固定にしない（中止/解析不能が先頭だと後続が永久に取れない）
    if wanted:
        off=int(state.get("result_cursor") or 0)%len(wanted)
        wanted=wanted[off:]+wanted[:off]
        state["result_cursor"]=(off+1)%len(wanted)
    _d0=diag_snapshot()
    # 払戻一覧は30分に1回まで（案A 2027-01-01。生成は約5分間隔）
    _pt=_until("pay_try_at")
    _pay_due=bool(wanted) and (_pt is None or now-_pt>=timedelta(minutes=30))
    if _pay_due and state.get("date")==str(day) and not circuit_open():
        attempted=True; state["pay_try_at"]=now.strftime("%Y-%m-%d %H:%M")
    elif wanted and not circuit_open():
        log.append("払戻は30分間隔のため次回生成で確認")
    try:
        results={} if circuit_open() or state.get("date")!=str(day) or not _pay_due else fetch_results(day,wanted)
        if results: actual_fetch=True; note_success()
    except BlockedError as _be:
        results={}; note_blocked("払戻",_be)
    log.append(f"払戻取得 {len(results)}レース")
    log.append(diag_line("払戻",_d0))
    def apply_results(races,results):
        n=0
        for r in races:
            got=results.get((r["jcd"],r["race_no"]))
            if got and r.get("result")!=got[0]:
                r["result"],r["payout"]=got
                if got[0]=="VOID":
                    r["hit"]=False; r["ana_hit"]=False if r.get("ana") else None
                    r["oana_hit"]=False if r.get("oana") else None
                else:
                    r["hit"]=got[0] in (r.get("tickets") or [])
                    r["ana_hit"]=(got[0]==r.get("ana")) if r.get("ana") else None
                    r["oana_hit"]=(got[0]==r.get("oana")) if r.get("oana") else None
                n+=1
        return n
    apply_results(state.get("races",[]),results)
    # 穴・大穴オッズ確認（案A）: 締切2時間前〜締切前の未確定レースだけ公式
    # オッズを見て、穴は7〜20位候補から20〜99.9倍、大穴は21〜90位・頭5/6
    # 候補から100倍以上の最上位を表示する。候補が無い/取得失敗は表示なし
    # （未取得）で正直に出す。確認済みは再取得失敗でも保持する。
    # 1回最大1レース・90分間隔で再確認、窓は締切60分前から（案A 2027-01-01）。
    odds_blocked_this_run=False
    if state.get("date")==str(day):
        def _mins_to(r):
            try:
                hh,mm=map(int,str(r.get("deadline")).split(":"))
            except Exception:
                return None
            return (now.replace(hour=hh,minute=mm,second=0,microsecond=0)-now).total_seconds()/60
        def _checked_at(r):
            try:
                return datetime.strptime(str(r.get("oana_odds_at")),"%Y-%m-%d %H:%M").replace(tzinfo=JST)
            except Exception:
                return None
        def _verified(r,key="oana"):
            od=r.get(key+"_odds")
            return bool(r.get(key)) and isinstance(od,(int,float)) and \
                (20<=od<100 if key=="ana" else od>=100)
        # 未確定レースの未確認穴・大穴は、取得遮断中でも表示しない（案A）。
        # 万舟枠は毎回再判定する（in_lose更新や確認失効で陳腐化させない）。
        for r in state.get("races",[]):
            if r.get("result"): continue
            for _k in ("ana","oana"):
                if not r.get(_k+"_cands") and r.get(_k):
                    r[_k+"_cands"]=[{"t":r[_k],"tags":r.get(_k+"_tags") or []}]
                if not _verified(r,_k):
                    r[_k]=None; r[_k+"_tags"]=[]
            _labels=[x for x in r.get("labels") or [] if x!="万舟枠"]
            if _verified(r) and isinstance(r.get("in_lose"),(int,float)) and r["in_lose"]>=0.55:
                _labels.append("万舟枠")
            r["labels"]=_labels
        odds_targets=[]
        for r in state.get("races",[]):
            if r.get("result") or not before_deadline(r): continue
            mt=_mins_to(r)
            if mt is None or mt>60:
                for _k in ("ana","oana"):
                    if not _verified(r,_k):  # 窓外の未確認（旧基準）は表示しない
                        r[_k]=None; r[_k+"_tags"]=[]
                r["labels"]=[x for x in r.get("labels") or [] if x!="万舟枠"] \
                    if not _verified(r) else r.get("labels") or []
                continue
            ca=_checked_at(r)
            if ca and now-ca<timedelta(minutes=90): continue
            # 取得失敗（未発売・欠場parse0等）は30分空けて再試行する。
            # 毎15分叩き続けると負荷増幅＋後続レースが窓を逃すため。
            try:
                ta=datetime.strptime(str(r.get("odds_try_at")),"%Y-%m-%d %H:%M").replace(tzinfo=JST)
            except Exception:
                ta=None
            if ta and now-ta<timedelta(minutes=90): continue
            odds_targets.append(r)
        odds_targets.sort(key=lambda r:r.get("deadline") or "99:99")
        odds_targets=odds_targets[:1]  # 案A: 1回1レースまで（2027-01-01）
        if odds_targets and not circuit_open() and not (_until('odds_blocked_until') and now<_until('odds_blocked_until')):
            # オッズは補助表示。attempted/actual_fetch/note_successに触らず、
            # 失敗してもfetch_ok・updated_at・水面/払戻の遮断に波及させない。
            _d0=diag_snapshot()
            odds_map,odds_failed,odds_blocked_this_run=fetch_odds(
                day,[(r["jcd"],r["race_no"]) for r in odds_targets])
            if odds_blocked_this_run:
                # オッズ403でも同一ホスト遮断。補助表示だからと水面・払戻を
                # 叩き続けるとペナルティが延びるため全取得を止める（2026-12-18）。
                # 成功済みオッズは使う。穴・大穴は未取得扱い。
                state["odds_blocked_until"]=(now+timedelta(minutes=120)).strftime("%Y-%m-%d %H:%M")
                note_blocked("穴・大穴オッズ")
                state["fetch_ok"]=False
            shown=none_qual=failed_n=ana_shown=0
            def _pick(r,odds,key):
                lo,hi=(20,100) if key=="ana" else (100,float("inf"))
                for c in r.get(key+"_cands") or []:
                    od=odds.get(c.get("t"))
                    if isinstance(od,(int,float)) and lo<=od<hi:
                        return (c,od)
                if not r.get(key+"_cands") and r.get(key):
                    od=odds.get(r[key])  # 候補欠落の旧レースは現行表示だけ判定
                    if isinstance(od,(int,float)) and lo<=od<hi:
                        return ({"t":r[key],"tags":r.get(key+"_tags") or []},od)
                return None
            for r in odds_targets:
                odds=odds_map.get((r["jcd"],r["race_no"]))
                if odds is None:
                    failed_n+=1
                    r["odds_try_at"]=now.strftime("%Y-%m-%d %H:%M")
                    for _k in ("ana","oana"):
                        if not _verified(r,_k):
                            r[_k]=None; r[_k+"_tags"]=[]; r[_k+"_odds"]=None
                    if not _verified(r):
                        r["labels"]=[x for x in r.get("labels") or [] if x!="万舟枠"]
                    continue
                r.pop("odds_try_at",None)
                for _k in ("ana","oana"):
                    pick=_pick(r,odds,_k)
                    r[_k+"_odds_at"]=now.strftime("%Y-%m-%d %H:%M")
                    if pick:
                        r[_k],r[_k+"_tags"]=pick[0]["t"],pick[0].get("tags") or []
                        r[_k+"_odds"]=pick[1]
                        if _k=="ana": ana_shown+=1
                        else: shown+=1
                    else:
                        r[_k]=None; r[_k+"_tags"]=[]; r[_k+"_odds"]=None
                        if _k=="oana": none_qual+=1
                labels=[x for x in r.get("labels") or [] if x!="万舟枠"]
                if _verified(r) and isinstance(r.get("in_lose"),(int,float)) and r["in_lose"]>=0.55:
                    labels.append("万舟枠")
                r["labels"]=labels
                # EVフィルタ検証基盤(2026-12-18): 取得済みオッズ表を再利用し
                # 追加取得なしで本線6点+穴・大穴のオッズとモデル確率を記録する。
                # 本線確率は損益分岐オッズの逆数(較正済みPL)、穴・大穴は
                # win_probのPL近似(未較正)。失敗しても表示・取得に波及させない。
                try:
                    _wp=r.get("win_prob") or []
                    def _pl(_t):
                        if len(_wp)!=6: return None
                        _q=[max(float(_v),1e-6)**model.wp_gamma for _v in _wp]
                        _qs=sum(_q); _a,_b,_c=(int(_x)-1 for _x in _t.split("-"))
                        return round(_q[_a]/_qs*_q[_b]/(_qs-_q[_a])*_q[_c]/(_qs-_q[_a]-_q[_b]),5)
                    _rows=[]; _be=r.get("breakeven") or []
                    for _i,_t in enumerate(r.get("tickets") or []):
                        _pr=(round(1.0/_be[_i],5) if _i<len(_be) and _be[_i] else _pl(_t))
                        _rows.append(["main",_t,odds.get(_t),_pr])
                    for _k in ("ana","oana"):
                        if r.get(_k):
                            _rows.append([_k,r[_k],odds.get(r[_k]),_pl(r[_k])])
                    r["ev"]={"at":now.strftime("%Y-%m-%d %H:%M"),"rows":_rows}
                except Exception as _e:
                    log.append(f"EV記録失敗 jcd={r.get('jcd')} r={r.get('race_no')}: {type(_e).__name__}")
            log.append(f"穴・大穴オッズ確認 {len(odds_targets)}レース 穴表示{ana_shown} 大穴表示{shown} 大穴該当なし{none_qual} 取得失敗{failed_n}")
            log.append(diag_line("穴・大穴オッズ",_d0))
            if failed_n and ODDS_DIAG.get("err"):
                log.append("オッズ取得失敗詳細 "+str(ODDS_DIAG["err"])[:300])
            with _BLOCKED_LOCK:
                _BLOCKED_HOSTS.discard("www.boatrace.jp")
    # 実績はレース単位台帳で確定分から加算（全確定待ちで永久欠落させない）
    races=state.get("races",[])
    if state.get("date")==str(day) and races:
        changed=count_perf(state,str(day),races)
        if changed: log.append(f"実績台帳更新 {changed}レース")
    # 前日以前の未確定を履歴から確定する（夜レース・中止・取得漏れの回収）。
    # 昇格で当日ページは既に公開済みなので、ここでネットワークを使っても朝表示は壊れない。
    for hdate in sorted(state.get("history",{})):
        if hdate>=str(day): continue
        hd=state["history"][hdate]; hraces=hd.get("races",[])
        if not hraces: continue
        count_perf(state,hdate,hraces)
        unresolved=[(r["jcd"],r["race_no"]) for r in hraces if not r.get("result")]
        # オッズで403を受けた直後に同ホストを履歴払戻で再び叩かない
        # （遮断悪化防止。履歴回収は次回実行へ回す）。
        _ht=_until("history_try_at")
        if not unresolved or circuit_open() or odds_blocked_this_run or (_ht is not None and now-_ht<timedelta(minutes=60)): continue  # 履歴回収は60分に1回まで
        if int(hd.get("finalize_tries") or 0)>=8:
            # 8回試して取れない分は対象外として確定し、無限取得を止める
            for r in hraces:
                if not r.get("result"):
                    r["result"]="VOID"; r["payout"]=0; r["hit"]=False
            count_perf(state,hdate,hraces)
            log.append(f"履歴{hdate} 未確定{len(unresolved)}件を対象外で確定")
            continue
        hd["finalize_tries"]=int(hd.get("finalize_tries") or 0)+1; attempted=True; state["history_try_at"]=now.strftime("%Y-%m-%d %H:%M")
        try:
            hday=datetime.strptime(hdate,"%Y-%m-%d").date()
            hres=fetch_results(hday,unresolved)
            if hres: actual_fetch=True; note_success()
            if apply_results(hraces,hres):
                count_perf(state,hdate,hraces)
                log.append(f"履歴{hdate} 結果回収 {len(hres)}レース")
        except BlockedError as _be:
            note_blocked("履歴払戻",_be); break
        except Exception as e:
            log.append(f"履歴{hdate} 確定失敗: {type(e).__name__}")
        break  # 1実行で過去日は1日分まで（負荷と実行時間を抑える）
    # updated_atは「公式取得が遮断/失敗していないことを確認できた時刻」。
    # 実取得・昇格・未公開確認（PR #25）に加え、取得不要な生成
    # （水面キャッシュ有効・払戻対象なし）でも生成時刻まで進める。
    # 進めないとfetch_ok=trueでも見張り18分判定が誤発火する（2026-12-17）。
    # 遮断中・取得失敗時は従来どおり進めず、警告バナーを維持する。
    fetched=bool(promoted or actual_fetch)
    if attempted or promoted:
        state["fetch_ok"]=fetched
    elif not circuit_open():
        # 取得不要な回（水面キャッシュ有効・払戻対象なし）は正常。
        # 補助表示（オッズ）起因のfetch_ok=falseを張り付かせない。
        state["fetch_ok"]=True
    if state.get("fetch_ok") and not circuit_open() and (fetched or state.get("date")==str(day)):
        state["updated_at"]=now.strftime("%Y-%m-%d %H:%M")
    # entries_cacheは不完全な間トップアップ/後付けに要るので残す
    if not state.get("provisional") and state.get("entries_complete",True):
        state.pop("entries_cache",None)
    if (state.get("next_day") or {}).get("date","9999")<=str(day): state.pop("next_day",None)
    state["log"]=log
    write_checkpoint(state,now)
    adir=ROOT/"archive"; adir.mkdir(exist_ok=True)
    for d,hd in sorted(state.get("history",{}).items()):
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}",str(d)): continue
        try:
            _atomic_write(adir/f"{d}.html",render(state,now,archive_date=d))
        except Exception as e:
            print(f"archive render failed {d}: {e!r}",file=sys.stderr)
    print("\n".join(log)); print(f"races={len(races)} hits={sum(1 for r in races if r.get('hit'))}")

def fmt(v,unit=""):
    if v is None: return "未取得"
    return f"{v:g}{unit}" if isinstance(v,(int,float)) else f"{v}{unit}"

def archive_section(state,archive_date):
    hist=state.get("history",{})
    if archive_date:
        return "<p><a href='../index.html'>← トップへ戻る</a></p>"
    if not hist: return ""
    rows=""
    for d in sorted(hist,reverse=True):
        st=day_stats(hist[d].get("races",[]))
        ana_txt=(f" 🎯穴的中{st['ana_hits']}" if st.get("ana_hits") else "")+(
                 f" 💥大穴的中{st['oana_hits']}" if st.get("oana_hits") else "")
        rows+=(f"<div class='venue'><a href='archive/{html.escape(str(d))}.html'><b>{html.escape(str(d))}</b></a> "
               f"{st['done']}レース確定 予想6点的中{st['hits']} 回収率{st['rec']:.1f}%"
               f"（投資¥{st['stake']:,} 払戻¥{st['payout']:,}）{ana_txt}</div>")
    return f"<h2>日別アーカイブ</h2><p class='sub'>過去の自信度レースと実績を日付ごとに見返せます（6点×100円換算）。</p>{rows}"

def render(state,now,archive_date=None):
    if archive_date:
        hd=state.get("history",{}).get(archive_date,{})
        state={**state,"date":archive_date,"races":hd.get("races",[]),
               "venues":hd.get("venues",[]),"water":hd.get("water",{}),
               "updated_at":hd.get("updated_at",state.get("updated_at","")),"fetch_ok":True,
               "provisional":bool(hd.get("provisional")),
               "model_version":hd.get("model_version")}
    p={**_PERF_DEFAULT,**(state.get("performance") or {})}
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2} \d{2}:\d{2}",str(state.get("updated_at",""))):
        state={**state,"updated_at":"2000-01-01 00:00"}
    rec=100*p["payout"]/p["stake"] if p["stake"] else 0
    hitr=100*p["hits"]/p["races"] if p["races"] else 0
    def ana_stat(key,label):
        n=p.get(key+"_races",0); h=p.get(key+"_hits",0)
        if not n: return f"{label} 仮想記録はまだありません"
        return (f"{label} 仮想記録{n}レース 的中{h}（{100*h/n:.1f}%）"
                f"払戻¥{p.get(key+'_payout',0):,}（1点×100円換算）")
    ana_note=(f"🎯穴・💥大穴は買い目6点とは別のおまけ提示です。"
              f"2026-12-16から穴は公式オッズ20〜99.9倍、大穴は100倍以上（万舟級）のものだけ表示します"
              f"（締切3時間前から確認、該当なし・未取得のレースは表示しません）。"
              f"過去検証の的中率は旧基準で穴約2.5%・大穴約0.5%、回収率は100%未満です。"
              f"新基準: {ana_stat('ana2','穴')}／{ana_stat('oana2','大穴')}。"
              f"旧基準（変更日前）: {ana_stat('ana','穴')}／{ana_stat('oana','大穴')}。")
    water=state.get("water",{})
    venue_rows=""
    for jcd in range(1,25):
        w=water.get(str(jcd))
        if jcd in state.get("venues",[]):
            if w:
                rough=(w.get("wind_speed") or 0)>=5 or (w.get("wave_cm") or 0)>=5
                wd=f" 風向{w['wind_dir']}" if w.get("wind_dir") else ""
                venue_rows+=f"<div class='venue{' rough' if rough else ''}'><b>{VENUES[jcd]}</b> {fmt(w.get('weather'))} 風速{fmt(w.get('wind_speed'),'m')} 波{fmt(w.get('wave_cm'),'cm')}{wd} 気温{fmt(w.get('temp'),'℃')} 水温{fmt(w.get('water_temp'),'℃')}{' 🌊荒れ水面' if rough else ''}</div>"
            else:
                venue_rows+=f"<div class='venue'><b>{VENUES[jcd]}</b> 水面 未取得</div>"
        else:
            venue_rows+=f"<div class='venue off'><b>{VENUES[jcd]}</b> 非開催</div>"
    try:
        stamp=(ROOT/"data/stamp_b64.txt").read_text().strip()
        if not re.fullmatch(r"[A-Za-z0-9+/=\s]+",stamp): stamp=""
    except Exception:
        stamp=""  # スタンプ欠落でページ全体を落とさない
    races=state.get("races",[])
    def _conf(r):
        v=r.get("confidence")
        return float(v) if isinstance(v,(int,float)) and math.isfinite(v) else 0.0
    # 自信度%表示: A係数で公式B/K 2026-08-01〜12-14（20,797R）再較正。
    # 自信度帯ごとの実的中率（6点）へ換算したもの。帯中心点の線形補間。
    # 55%で頭打ちにし、誇張しない。
    # 2026-12-16以前のアーカイブは旧係数のconf（尺度が約2倍）なので旧換算表を使う。
    # 新表を当てると旧conf中央値0.8前後が全て上限55%に張り付き、表示が膨らむ（Wチェックで検出）。
    _CAL_OLD=[(0.15,21.7),(0.375,25.6),(0.50,28.3),(0.60,32.1),(0.70,33.3),
              (0.80,37.1),(0.90,38.2),(1.00,41.3),(1.125,46.5),(1.30,52.5)]
    _CAL_NEW=[(0.075,26.7),(0.127,27.5),(0.177,30.3),(0.225,33.9),(0.273,37.0),
              (0.323,40.9),(0.372,42.3),(0.422,45.8),(0.473,46.4),(0.532,53.7)]
    # 換算表は採点モデルの版で選ぶ。版刻印が無い旧データは日付で判定する。
    _mv=state.get("model_version")
    _CAL=_CAL_NEW if _mv==MODEL_VERSION else _CAL_OLD
    def _conf_pct(c):
        if c<=_CAL[0][0]: return _CAL[0][1]
        for (x0,y0),(x1,y1) in zip(_CAL,_CAL[1:]):
            if c<=x1: return y0+(y1-y0)*(c-x0)/(x1-x0)
        return min(55.0,_CAL[-1][1]+(c-_CAL[-1][0])*10)
    top10={id(r) for r in sorted(races,key=lambda x:-_conf(x))[:10]}
    def _il(r):
        v=r.get("in_lose")
        return float(v) if isinstance(v,(int,float)) and math.isfinite(v) else None
    _ils=[(_il(r),id(r)) for r in races if _il(r) is not None]
    are_id=max(_ils)[1] if _ils and max(_ils)[0]>=0.55 else None
    tep_id=min(_ils)[1] if _ils and min(_ils)[0]<=0.35 else None
    maxconf=max((_conf(r) for r in races),default=1) or 1
    if maxconf<=0: maxconf=1
    cards=""
    for r in races:
        payout=int(r.get("payout") or 0)
        if r.get("result")=="VOID":
            res="中止・返還（実績対象外）"
        elif r.get("result"):
            res=f"結果 {html.escape(str(r['result']))} {'予想6点的中 払戻¥'+format(payout,',') if r.get('hit') else '予想6点は外れ'}"
        else:
            res="結果待ち"
        img=(f"<div class='stampwrap'><img class='stamp' src='data:image/png;base64,{stamp}' alt='的中'>"
             f"<div class='stampamt'>¥{payout:,}</div></div>") if r.get("hit") and stamp else ""
        _be=r.get("breakeven") or []
        chips="".join(f"<span class='chip'>{html.escape(str(t))}"
                      +(f"<small class='be'>分岐×{_be[i]:.0f}</small>" if i<len(_be) and isinstance(_be[i],(int,float)) else "")
                      +"</span>" for i,t in enumerate(r.get("tickets",[])))
        gold=" gold" if id(r) in top10 else ""
        topbadge="<span class='topbadge'>自信度 上位10</span>" if gold else ""
        if id(r)==are_id: topbadge+="<span class='arebadge'>💥 一番荒れる</span>"
        if id(r)==tep_id: topbadge+="<span class='tepbadge'>🎯 本命・鉄板</span>"
        il=_il(r)
        il_row=(f"<div class='inlose'>1号艇が敗れる確率 <b>約{il*100:.0f}%</b>"
                +(f"<span class='atag'>{html.escape(str(r['are_band']))}</span>" if r.get('are_band') else "")
                +("".join(f"<span class='atag'>{html.escape(str(x))}</span>" for x in r.get('labels') or []))
                +("<span class='danger'>⚠️危険な本命（A1イン評価低）</span>" if r.get('danger') else "")
                +"</div>") if il is not None else ""
        _wp=r.get("win_prob") or []
        wp_row=("<div class='winprob'><small>1着確率</small>"
                +"".join(f"<span class='wpb'>{i+1}号<b>{v*100:.0f}%</b><i style='width:{max(3,round(v*100))}%'></i></span>"
                         for i,v in enumerate(_wp) if isinstance(v,(int,float)))
                +"</div>") if len(_wp)==6 else ""
        bar=min(100,max(4,round(100*_conf(r)/maxconf)))
        # 穴・大穴チップ（おまけ提示）と的中強調
        def tag_spans(tags):
            return "".join(f"<span class='atag'>{html.escape(t)}</span>" for t in tags or [])
        ana_row=""
        # 表示側でも帯を守る: 未確定レースはオッズ確認済み・帯内のものだけ
        # チップを出す（state不整合や旧基準残存で小穴を大穴と名乗らない）。
        # 確定済みは当時の表示をそのまま残す（過去分は書き換えない）。
        def _shown(key):
            if not r.get(key): return False
            if r.get("result"): return True
            _od=r.get(key+"_odds")
            return isinstance(_od,(int,float)) and \
                (20<=_od<100 if key=="ana" else _od>=100)
        if _shown("ana") or _shown("oana"):
            ana_row="<div class='anachips'>"
            def _od_txt(key):
                _od=r.get(key+"_odds")
                if not isinstance(_od,(int,float)): return ""
                return f" ×{_od:.1f}倍".replace(".0倍","倍")
            if _shown("ana"):
                ana_row+=f"<span class='ana'>🎯 穴 {html.escape(str(r['ana']))}{_od_txt('ana')}</span>{tag_spans(r.get('ana_tags'))}"
            if _shown("oana"):
                ana_row+=f"<span class='oana'>💥 大穴 {html.escape(str(r['oana']))}{_od_txt('oana')}</span>{tag_spans(r.get('oana_tags'))}"
            _at=r.get("oana_odds_at") or r.get("ana_odds_at")
            if _at and (_shown("ana") or _shown("oana")) and (r.get("ana_odds") or r.get("oana_odds")):
                ana_row+=f"<span class='atag'>オッズ{html.escape(str(_at)[11:16])}時点</span>"
            ana_row+="</div>"
        ana_banner=""
        if r.get("ana_hit"):
            ana_banner+=f"<div class='anahit'>🎯 穴的中！ ¥{payout:,}</div>"
        if r.get("oana_hit"):
            ana_banner+=f"<div class='oanahit'>💥 大穴的中！！ ¥{payout:,}</div>"
        hitcls=(" oanahitcard" if r.get("oana_hit")
                else " anahitcard" if r.get("ana_hit") else "")
        cards+=(f"<div class='card{gold}{hitcls}'><div class='cardmain'>"
                f"<div class='cardhead'><span class='deadline'>{html.escape(str(r.get('deadline') or '未取得'))} 締切</span> "
                f"<b>{html.escape(str(r.get('venue','')))}</b> <span class='rno'>{html.escape(str(r.get('race_no','')))}R</span> {topbadge}"
                f"<span class='conf'><small>自信度</small><b>約{_conf_pct(_conf(r)):.0f}%</b></span></div>"
                f"<div class='bar'><span style='width:{bar}%'></span></div>"
                f"<div class='title'>{html.escape(r.get('title') or '')}</div>"
                f"<div class='chips'>{chips}</div>{il_row}{wp_row}{ana_row}{ana_banner}"
                f"<div class='res'>{res}</div></div>{img}</div>")
    if not cards: cards="<p>当日の自信度レースは未取得です。</p>"
    # 障害対策: 更新が止まったら閲覧者にも分かるよう、表示時刻との差で警告を出す
    stale_script = "" if archive_date else (
        "<script>(function(){"
        f"var upd=new Date('{(state.get('generated_at') or state['updated_at'])[:10]}T{(state.get('generated_at') or state['updated_at'])[11:16]}:00+09:00');"
        "var now=new Date();"
        "var jst=new Date(now.getTime()+(now.getTimezoneOffset()+540)*60000);"
        "var age=(now-upd)/60000;"
        "var daytime=jst.getHours()>=6&&jst.getHours()<22;"
        "if(daytime&&age>30){var d=document.createElement('p');d.className='warn';"
        "d.textContent='⚠️ 自動更新が止まっている可能性があります（最終更新 '+Math.floor(age)+'分前）。表示は古い場合があります。';"
        "document.querySelector('.wrap').prepend(d);}})();</script>")
    # 時刻表示の分離: 生成時刻と水面取得時刻を分けて出し、
    # どちらが古いか閲覧者に分かるようにする。
    if archive_date:
        _time_pills=f"<span class=\"pill\">更新: {state['updated_at']} JST</span>"
    else:
        _gen=state.get("generated_at") or state["updated_at"]
        _time_pills=f"<span class=\"pill\">生成: {_gen} JST</span>"
        _wu=state.get("water_updated_at")
        if _wu:
            _time_pills+=f"<span class=\"pill\">水面取得: {_wu} JST</span>"
    return f"""<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>ボート日和（お試し公開中）</title>
<style>
*{{box-sizing:border-box}}
body{{font-family:-apple-system,'Hiragino Sans','Noto Sans JP',sans-serif;margin:0;background:#e9eff4;color:#12242f;line-height:1.55;font-size:15px}}
.wrap{{max-width:720px;margin:0 auto;padding:0 12px 24px}}
.hero{{background:linear-gradient(135deg,#06344d 0%,#0a5d86 45%,#0b8a9c 100%);color:#fff;padding:20px 14px 16px}}
.hero .inner{{max-width:720px;margin:0 auto}}
.hero h1{{margin:0;font-size:27px;letter-spacing:.02em;display:flex;align-items:center;gap:10px;flex-wrap:wrap}}
.badge{{background:#f6c945;color:#3a2c00;border-radius:999px;padding:4px 14px;font-size:13px;font-weight:700;white-space:nowrap}}
.hero p{{margin:10px 0 0;font-size:14px;line-height:1.55}}
.pill{{display:inline-block;border:1px solid rgba(255,255,255,.55);background:rgba(255,255,255,.10);border-radius:9px;padding:3px 11px;margin:9px 6px 0 0;font-size:13px}}
h2{{font-size:20px;margin:20px 0 4px}}
.sub{{color:#5a7180;font-size:14px;margin:0 0 12px}}
.stats{{display:flex;gap:10px}}
.stat{{flex:1;background:#fff;border:1px solid #c9d8e2;border-radius:14px;padding:10px 4px;text-align:center}}
.stat b{{display:block;font-size:23px;color:#0a6ea8}}
.stat span{{color:#5a7180;font-size:13px}}
.note{{background:#fff;border:1px solid #c9d8e2;border-radius:16px;padding:12px 16px;margin-top:12px;font-size:14px}}
.venue{{background:#fff;border:1px solid #c9d8e2;border-radius:12px;padding:7px 12px;margin:5px 0;font-size:14px}}
.rough{{background:#fff3cd;border-color:#e3c878}} .off{{color:#93a7b4}}
.card{{display:flex;justify-content:space-between;align-items:center;background:#fff;border:1.5px solid #c9d8e2;
border-radius:14px;padding:10px 12px;margin:8px 0;gap:8px}}
.card.gold{{border-color:#c98a12;border-width:2px}}
.cardmain{{flex:1;min-width:0}}
.cardhead{{display:flex;align-items:center;gap:8px;flex-wrap:wrap}}
.deadline{{color:#0a6ea8;font-weight:800;font-size:16px}}
.rno{{background:#dcebf3;border-radius:7px;padding:1px 9px;font-weight:700}}
.topbadge{{background:#fdf0d0;border:1px solid #e3c878;color:#9a6a00;border-radius:999px;padding:1px 10px;font-size:12px;font-weight:700}}
.conf{{margin-left:auto;text-align:right;line-height:1.1}}
.conf small{{display:block;color:#5a7180;font-size:11px}}
.conf b{{font-size:19px}}
.bar{{height:6px;background:#dce8ef;border-radius:99px;margin:10px 0;overflow:hidden}}
.bar span{{display:block;height:100%;background:linear-gradient(90deg,#0a6ea8,#0aa08c);border-radius:99px}}
.title{{color:#42586a;font-size:14px}}
.chips{{margin:6px 0}}
.be{{display:block;font-size:10px;color:#7a8a94;font-weight:400}}
.danger{{display:inline-block;background:#fdecea;border:1px solid #c0392b;color:#c0392b;border-radius:9px;padding:1px 8px;margin-left:4px;font-weight:700;font-size:12px}}
.winprob{{display:flex;gap:6px;flex-wrap:wrap;align-items:flex-end;margin:2px 0 6px;font-size:12px;color:#5a6b74}}
.wpb{{position:relative;display:inline-block;min-width:52px;padding-bottom:5px}}
.wpb i{{position:absolute;left:0;bottom:0;height:4px;background:#1a7f8c;border-radius:2px}}
.chip{{display:inline-block;background:#f2f7fa;border:1px solid #c9d8e2;border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:700}}
.res{{font-size:14px;color:#42586a}}
.anachips{{margin:2px 0 6px}}
.ana{{display:inline-block;border:1.5px solid #7b3fa0;color:#7b3fa0;background:#f7f0fb;border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:800}}
.oana{{display:inline-block;border:1.5px solid #c0392b;color:#c0392b;background:linear-gradient(135deg,#fdf3d7,#fdecea);border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:800}}
.arebadge{{background:#fdecea;border:1px solid #e0a3a3;color:#c0392b;border-radius:999px;padding:1px 10px;font-size:12px;font-weight:800}}
.tepbadge{{background:#e6f4ea;border:1px solid #9ccc9c;color:#1e7a34;border-radius:999px;padding:1px 10px;font-size:12px;font-weight:800}}
.inlose{{font-size:13px;color:#5a7180;margin:2px 0}}
.atag{{display:inline-block;color:#5a7180;background:#eef3f6;border-radius:999px;padding:1px 8px;margin:2px 4px 2px 0;font-size:12px}}
.anahit{{color:#7b3fa0;font-weight:900;font-size:19px;margin:4px 0}}
.oanahit{{color:#c0392b;font-weight:900;font-size:23px;margin:4px 0}}
.card.anahitcard{{border-color:#7b3fa0;border-width:2.5px;box-shadow:0 0 0 3px rgba(123,63,160,.18)}}
.card.oanahitcard{{border-color:#c0392b;border-width:3px;box-shadow:0 0 0 4px rgba(246,201,69,.45)}}
.stampwrap{{flex:none;text-align:center}}
.stamp{{width:72px;height:72px;display:block}}
.stampamt{{color:#c0392b;font-weight:800;font-size:16px;margin-top:2px}}
.warn{{background:#fdecea;border:1px solid #e0a3a3;border-radius:12px;padding:8px 12px}}
details{{background:#fff;border:1px solid #c9d8e2;border-radius:16px;padding:12px 16px;margin-top:20px}}
small{{color:#5a7180}}
.title,.venue,.note,.res{{overflow-wrap:anywhere}}
@media (max-width:480px){{
body{{font-size:14px}} .hero h1{{font-size:23px}} .stat b{{font-size:19px}}
.card{{padding:9px 10px;gap:6px}} .stamp{{width:56px;height:56px}} .stampamt{{font-size:14px}}
.deadline{{font-size:15px}} .conf b{{font-size:17px}} .chip,.ana,.oana{{padding:3px 9px}}
.oanahit{{font-size:20px}} .anahit{{font-size:17px}}
}}
</style></head><body>
<div class="hero"><div class="inner">
<h1>ボート日和 <span class="badge">お試し公開中</span></h1>
<p>全国の開催場の水面コンディションと、その日の自信度上位レースをまとめた個人用の道具です。自分用に作ったものを、無料でお試し公開しています。</p>
<span class="pill">{'アーカイブ '+archive_date if archive_date else '本日の開催 '+str(len(state.get('venues',[])))+'場'}</span>{_time_pills}<span class="pill">6時〜22時に15分ごとに自動更新</span>
</div></div>
<div class="wrap">
{'' if state.get('fetch_ok',True) else '<p class="warn">⚠️ 公式データを取得できていないため、表示は前回取得時点のものです。</p>'}
{ '<p class="warn">水面データ取得前の暫定表示です。水面が取れ次第、自信度・買い目を再計算します。</p>' if state.get('provisional') else ''}
<h2>これまでの実績{'（現在までの累計）' if archive_date else ''}</h2>
<p class="sub">正直に、盛らずに公開しています</p>
<div class="stats">
<div class="stat"><b>{p['races']}</b><span>対象レース</span></div>
<div class="stat"><b>{rec:.1f}%</b><span>回収率</span></div>
<div class="stat"><b>{hitr:.1f}%</b><span>的中率</span></div>
</div>
<div class="note">※ この{p['races']}レースには<b>仮想記録{p.get('virtual',0)}レース</b>が含まれます。投資¥{p['stake']:,} 払戻¥{p['payout']:,}（6点×100円換算）。回収率は<b>100%を超えていません</b>。2026-12-12までは実購入＋仮想65レース、2026-12-13以降は自信度上位レースの仮想記録（6点×100円換算）を加算します。</div>
<div class="note">{ana_note}</div>
<h2>自信度上位レース（{state.get('date','')}）</h2>
<p class="sub">買い目は選別6点。金色の枠は{'その日' if archive_date else '本日'}とくに自信度が高い上位10レースです。🎯穴・💥大穴はおまけ提示です。自信度の%は、過去検証で同じ自信度帯だったレースの実的中率への換算です（的中の保証ではありません）。「1号艇が敗れる確率」は公式成績2026年8〜12月（約2万レース）で較正した推定で、表示は80%上限です。💥一番荒れる／🎯本命・鉄板は表示レース内での相対ラベルです。</p>
{cards}
<h2>全24場 水面</h2>{venue_rows}
{archive_section(state,archive_date)}
<details><summary>データの根拠（エビデンス）</summary>
<p>出走表は公式Bファイル、水面・払戻はboatrace.jp公式ページから取得。自信度は勝率・当地勝率・
モーター2連率・級別・艇番・会場イン強さ・風波・仕掛け型から120通りを順位付けし、土台3点＋
選別遊び3点、自信度＝1位と6位のスコア差。表示する自信度%は、そのスコア差を
公式成績2026-08-01〜12-14（20,797レース）における自信度帯ごとの
実的中率（6点）へ換算した目安です（例: スコア差0.23前後→約34%、0.32前後→約41%）。
標本の小さい最上位帯は55%で頭打ちにしています。あくまで過去の割合で、
個々のレースの的中を保証するものではありません。2026-10-01〜12-14（11,285レース）の検証で自信度上位25%は
的中率約43.9%・回収率約77.3%（100%未満）。🎯穴は順位7〜20位で頭が土台と違う候補から公式3連単オッズ20〜99.9倍の最上位1点、
💥大穴は21〜90位で頭5/6号艇の候補から同100倍以上（万舟級）の最上位1点だけを
表示します（2026-12-16から。締切3時間前〜締切前に確認し、該当なし・
オッズ未取得のレースでは表示しません。旧基準の過去検証は穴 的中率約2.5%・
平均払戻約2,610円、大穴21〜60位 的中率約0.5%・平均払戻約21,981円）。
どちらも回収率は100%未満のおまけ提示で、実績は予想6点と混ぜず別枠の仮想記録にし、
新基準分は変更日を境に旧基準と分けて集計します。
取得できない項目は「未取得」と表示し推測しません。</p></details>
<p><small>免責: 無料・個人利用のお試し公開です。ノンクレームでお願いします。的中・利益は保証しません。
参考にする場合は自己責任で。連絡先: muse-r2l2@muse.ai（鬼徹）</small></p>
</div>{stale_script}</body></html>"""

if __name__=="__main__":
    main()
