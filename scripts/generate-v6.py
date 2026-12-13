#!/usr/bin/env python3
"""ボート日和 GitHub Pages版 生成スクリプト v6（朝スタート完全予防 2026-12-14）。
前夜プリ生成: 翌日Bファイルを夜のうちに取得・採点し state.next_day に保持。
朝はネットワーク無しで昇格して当日ページを即公開し、水面・払戻は後付けで enrich する。
生成途中でtimeout killされても、チェックポイント書き込み済みstateをworkflowがcommitする。
公式Bファイル（出走表）＋boatrace.jp（水面・払戻）を取得し、自信度モデルで
上位25%レースを選び、静的HTMLを生成する。取得できない項目は「未取得」。
状態（実績・当日レース・結果）は data/state.json に保持し、Actionsがコミットする。
"""
import gzip, html, itertools, json, os, random, re, socket, subprocess, sys, threading, time, unicodedata, urllib.error, urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
JST = timezone(timedelta(hours=9))
VENUES = {1:"桐生",2:"戸田",3:"江戸川",4:"平和島",5:"多摩川",6:"浜名湖",7:"蒲郡",8:"常滑",
9:"津",10:"三国",11:"びわこ",12:"住之江",13:"尼崎",14:"鳴門",15:"丸亀",16:"児島",
17:"宮島",18:"徳山",19:"下関",20:"若松",21:"芦屋",22:"福岡",23:"唐津",24:"大村"}
CLASS_BONUS = {"A1":0.5,"A2":0.25,"B1":0.0,"B2":-0.3}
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
    """403(Akamai遮断)。その実行では同一ホストへ二度と投げない合図。"""

# 全リクエスト共通レート制限: 開始間隔1.2秒+ジッタ。並列バーストを潰す。
_RATE_LOCK=threading.Lock(); _RATE_LAST=[0.0]
def _rate_wait():
    with _RATE_LOCK:
        wait=_RATE_LAST[0]+1.2+random.uniform(0,0.6)-time.time()
        if wait>0: time.sleep(wait)
        _RATE_LAST[0]=time.time()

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

def fetch(url, timeout=30, max_attempts=3):
    last=None
    for i in range(max_attempts):
        t0=time.time()
        with _DIAG_LOCK: DIAG["attempts"]+=1
        try:
            _rate_wait()
            req=urllib.request.Request(url,headers=UA)
            with urllib.request.urlopen(req,timeout=timeout) as r:
                data=r.read()
                if r.headers.get("Content-Encoding")=="gzip":
                    data=gzip.decompress(data)
            with _DIAG_LOCK: DIAG["seconds"]+=time.time()-t0
            return data
        except Exception as e:
            with _DIAG_LOCK: DIAG["seconds"]+=time.time()-t0
            _diag_fail(_err_kind(e)); last=e
            if isinstance(e,urllib.error.HTTPError) and e.code==403:
                raise BlockedError(f"403 blocked: {url}") from e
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

class Model:
    def __init__(self, params):
        self.vir = params["venue_in_rate"]
        self.ms = {int(k):v for k,v in params["makuri_share"].items()}
        rates = sorted(self.vir.items(), key=lambda kv: kv[1])
        self.in_weak = {v for v,_ in rates[:8]}
        self.in_strong = {v for v,_ in rates[-8:]}
    def tickets(self, venue, wind_dir, wind_speed, wave_cm, racers):
        wc = wind_class(venue, wind_dir); wind = wind_speed or 0; wave = wave_cm or 0
        rough = wind>=5 or wave>=5
        in_adj = (self.vir.get(venue,0.53)-0.53)*2.0
        bs = []
        for r in sorted(racers, key=lambda x:x["boat"]):
            b=r["boat"]; s=(r.get("win") or 0)+0.30*(r.get("local_win") or 0)+(r.get("motor2") or 0)/100.0+CLASS_BONUS.get(r.get("cls"),0.0)
            if b==1: s+=1.8+in_adj
            elif b==2: s+=0.6
            elif b==3: s+=0.05
            if rough:
                if b==1: s-=0.10
                elif b>=4: s+=0.08
            if wc=="tail" and wind>=3:
                if b==1: s+=0.15
                elif b==2: s+=0.10
            if wc=="head" and wind>=3:
                if b==1: s-=0.05
                elif b in (3,4): s+=0.12
            if b>=3: s+=(self.ms.get(r.get("racer_no"),0.30)-0.30)*0.5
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
        ana=next((t for t in ranked[6:20]
                  if t[0]+1 not in base_heads and t not in six_set),None)
        if ana is None:  # 候補が尽きた稀な場合だけ範囲を広げる
            ana=next((t for t in ranked[20:40]
                      if t[0]+1 not in base_heads and t not in six_set),None)
        # 大穴B: 21〜60位で頭5/6号艇の最上位（的中率約0.5%のおまけ提示）
        oana=next((t for t in ranked[20:60]
                   if t[0]+1 in (5,6) and t not in six_set),None)
        if oana is None:
            oana=next((t for t in ranked[60:90]
                       if t[0]+1 in (5,6) and t not in six_set),None)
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
        return ([fmt_t(t) for t in six], round(conf,3),
                fmt_t(ana) if ana else None, fmt_t(oana) if oana else None,
                tags(ana), tags(oana))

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
        if m: jcd=int(m.group(1)); race=None; cur=None; continue
        # レース行: 「1R 予選 H1800m 電話投票締切予定10:30」等の緩い形。
        # 締切時刻が別行/欠落でもレース番号だけ拾う。
        m=re.match(r"^\s*(\d{1,2})\s*R(?![0-9A-Za-z])\s+(\S.*)$",line)
        if m and jcd and 1<=int(m.group(1))<=12:
            race=int(m.group(1)); cur=None
            rest=m.group(2)
            tm=re.search(r"(\d{1,2}):(\d{2})",rest) or re.search(r"(\d{1,2})時(\d{2})分",rest)
            deadline=f"{int(tm.group(1)):02d}:{tm.group(2)}" if tm else None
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
        m=re.match(r"^\s*([1-6])\s+(\d{4})(?!\d).*?(A1|A2|B1|B2)(?![0-9A-Za-z])\s*(.*)$",line)
        if m and jcd and race:
            nums=re.findall(r"\d+(?:\.\d+)?",m.group(4))
            if len(nums)<4: continue
            nums+=["0"]*(6-len(nums))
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
        if m: jcd=int(m.group(1)); race=None; cur=None; continue
        m=re.match(r"^\s*(\d{1,2})\s*R(?![0-9A-Za-z])\s+(\S.*)$",line)
        if m and jcd and 1<=int(m.group(1))<=12:
            race=int(m.group(1)); cur=None; rest=m.group(2)
            tm=re.search(r"(\d{1,2}):(\d{2})",rest)
            deadline=f"{int(tm.group(1)):02d}:{tm.group(2)}" if tm else None
            title=re.sub(r"\s*H\s*1800\s*m.*$","",rest).strip()
            continue
        m=re.match(r"^\s*([1-6])\s+(\d{4})(?!\d)\s+(.*)$",line)
        if m and jcd and race:
            rest=m.group(3)
            cm=re.search(r"(A1|A2|B1|B2)",rest)
            nums=re.findall(r"\d+(?:\.\d+)?",rest[cm.end():] if cm else rest)
            if not cm and nums and float(nums[0])>20:
                nums=nums[1:]  # 級別なし時は先頭の体重を落として勝率から読む
            if len(nums)<4: continue
            nums+=["0"]*(6-len(nums))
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

def fetch_entries(day):
    # 形式変化対策3: ファイル名の大文字小文字・拡張子の揺れを順に試す
    raw=None; url=None; last=None
    for name in (f"b{day:%y%m%d}.lzh",f"B{day:%y%m%d}.lzh",
                 f"b{day:%y%m%d}.LZH",f"B{day:%y%m%d}.LZH"):
        url=f"https://www1.mbrace.or.jp/od2/B/{day:%Y%m}/{name}"
        try:
            cand=fetch(url,timeout=12,max_attempts=1)
        except BlockedError:
            raise  # 403で候補を叩き続けない（ペナルティ延長防止）
        except Exception as e:
            last=e; continue
        if len(cand)>=100 and cand[2:5]==b"-lh":
            raw=cand; break
        last=RuntimeError(f"LZHでない size={len(cand)} head={cand[:120]!r} url={url}")
    if raw is None:
        raise RuntimeError(f"Bファイル全候補失敗 last={last!r}")
    # Akamai等の403はHTMLが返る。LZH署名（offset2の"-lh"）で検証し、
    # 違う場合はサイズと先頭をエラーに残す（詳細空の失敗を二度と出さない）。
    if len(raw)<100 or raw[2:5]!=b"-lh":
        raise RuntimeError(f"Bファイル応答がLZHでない size={len(raw)} head={raw[:120]!r} url={url}")
    Path("/tmp/b.lzh").write_bytes(raw)
    subprocess.run(["rm","-rf","/tmp/bout"],check=False)
    r=subprocess.run(["7z","x","-y","-o/tmp/bout","/tmp/b.lzh"],capture_output=True,text=True)
    if r.returncode!=0:
        raise RuntimeError(f"7z展開失敗 rc={r.returncode} stdout={r.stdout[-500:]} stderr={r.stderr[-500:]}")
    # 中身は B261213.TXT のように大文字拡張子のことがある。大文字小文字を問わず探す。
    files=[p for p in Path("/tmp/bout").rglob("*") if p.is_file()]
    txts=[p for p in files if p.suffix.lower()==".txt"] or files
    if not txts:
        raise RuntimeError(f"展開後にファイルなし 7z出力={r.stdout[-500:]}")
    # 中身ファイルが複数ある場合は全て試し、最も多く拾えたものを採用
    entries=[]; text=""
    for p in txts:
        t=decode_bfile(p.read_bytes())
        got=parse_bfile(t) or parse_bfile_loose(t)
        if len(got)>len(entries): entries, text = got, t
        if not text: text=t
    if not entries:
        lines=text.splitlines()
        diag=(f"行数={len(lines)} BBGN={text.count('BBGN')} "
              f"級別={len(re.findall(r'[AB][12]',_norm(text)))} "
              f"締切={text.count('締切')}")
        head=" / ".join(_norm(l).strip()[:120] for l in lines[:20])
        raise RuntimeError(f"Bファイル解析0件 file={txts[0].name} size={txts[0].stat().st_size} {diag} 先頭20行: {head}")
    return entries

def fetch_water(day, jcds):
    """beforeinfoから場の水面を取得（P0: 公式応答遅延対策）。
    初回はwww・1Rのみ。200だがマーカー不足の時だけ2R/3R・host切替。
    ネットワーク失敗は場あたり最大2試行。最初の並列バッチ全滅なら打ち切る。"""
    def parse(h):
        h=html.unescape(h)
        h=re.sub(r"<[^>]+>"," ",h); h=re.sub(r"\s+"," ",h).translate(FW)
        def num(pat):
            m=re.search(pat,h); return float(m.group(1)) if m else None
        wind=num(r"風速\s*(\d+(?:\.\d+)?)\s*m") or num(r"風\s*(\d+(?:\.\d+)?)\s*m")
        wave=num(r"波高\s*(\d+(?:\.\d+)?)\s*cm") or num(r"波\s*(\d+(?:\.\d+)?)\s*cm")
        temp=num(r"気温\s*(\d+(?:\.\d+)?)\s*[℃度]"); wtemp=num(r"水温\s*(\d+(?:\.\d+)?)\s*[℃度]")
        score=sum(v is not None for v in (wind,wave,temp,wtemp))
        return score,h,wind,wave,temp,wtemp
    def one(jcd):
        best=None; net_fail=0
        routes=[("www.boatrace.jp",1),("www.boatrace.jp",2)]  # 朝対策: 最大2経路
        for idx,(host,rno) in enumerate(routes):
            if idx>0 and best is None:
                # 初回がネットワーク失敗: 同一経路を1回だけ再試行して終了（最大2試行）
                if net_fail>=2: break
                host,rno="www.boatrace.jp",1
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
            if best[0]>=2: break
            # 200だがマーカー不足の時だけ次のrno/hostへ進む
        if best is None:
            raise RuntimeError(f"water all routes failed jcd={jcd}")
        _,h,wind,wave,temp,wtemp=best
        m=re.search(r"(晴|曇り|曇|雨|雪)",h); weather=m.group(1) if m else None
        m=re.search(r"風向\s*(北東|南東|南西|北西|北|南|東|西)",h)
        return jcd,{"weather":weather,"wind_speed":wind,"wave_cm":wave,"temp":temp,
                    "water_temp":wtemp,"wind_dir":m.group(1) if m else None}
    water={}
    jcds=list(jcds)
    _deadline=time.time()+150  # 朝対策: 水面全体で150秒上限、部分取得で返す
    for bi in range(0,len(jcds),2):  # 403対策: 並列2
        if bi>0 and time.time()>_deadline:
            _diag_fail("water_deadline_abort"); break
        batch=jcds[bi:bi+2]; got=0
        with ThreadPoolExecutor(max_workers=2) as ex:
            futs={ex.submit(one,jcd):jcd for jcd in batch}
            for fut in as_completed(futs):
                jcd=futs[fut]
                try:
                    k,v=fut.result(); water[k]=v; got+=1
                except BlockedError:
                    raise
                except Exception as e:
                    print(f"water jcd={jcd} failed: {e}",file=sys.stderr)
        if bi==0 and got==0 and len(jcds)>len(batch):
            # 全滅パターンの早期終了: 残り場へ投げ続けて公式をさらに遅くしない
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

def fetch_results(day, wanted=()):
    """払戻 {(jcd,race):(combo,payout)}。一覧→個別結果ページの順で堅牢に。"""
    out={}
    if not wanted:
        return out  # 朝対策: 締切+10分過ぎレースが無ければ払戻取得しない
    for url in (f"https://www.boatrace.jp/owpc/pc/race/pay?hd={day:%Y%m%d}",):
        try:
            text=_text(fetch(url,timeout=15,max_attempts=1).decode("utf-8",errors="replace"))
        except BlockedError:
            raise
        except Exception as e:
            print(f"pay fetch failed {url}: {e}",file=sys.stderr); continue
        names=sorted(VENUES.items(),key=lambda kv:-len(kv[1]))
        pat="("+"|".join(re.escape(n) for _,n in names)+")"
        parts=re.split(pat,text); name2jcd={n:j for j,n in VENUES.items()}
        for i in range(1,len(parts)-1,2):
            jcd=name2jcd[parts[i]]; block=parts[i+1]
            for m in re.finditer(r"(\d{1,2})R\b.{0,40}?"+COMBO+r"\s*[¥￥]?\s*([\d,]{3,})",block):
                race=int(m.group(1))
                if 1<=race<=12 and (jcd,race) not in out:
                    out[(jcd,race)]=(f"{m.group(2)}-{m.group(3)}-{m.group(4)}",
                                      int(m.group(5).replace(",","")))
        print(f"pay list {url} -> {len(out)}",file=sys.stderr)
        if out: break
        print(f"pay parse 0 sample: {text[:1000]}",file=sys.stderr)
    # 個別結果ページ（raceresult）で未取得分を補完: 「3連単 3 - 1 - 4 ¥14,150」形式。
    # 直列だと未確定レースが多い朝に数分〜十数分かかるため並列化する。
    missing=[(jcd,race) for jcd,race in wanted if (jcd,race) not in out][:5]  # 403対策: 1回5件まで
    def one(item):
        jcd,race=item
        text=_text(fetch(f"https://www.boatrace.jp/owpc/pc/race/raceresult?rno={race}&jcd={jcd:02d}&hd={day:%Y%m%d}",timeout=15,max_attempts=1).decode("utf-8",errors="replace"))
        m=re.search(r"3\s*連\s*単.{0,20}?"+COMBO+r"\s*[¥￥]?\s*([\d,]{3,})",text)
        if not m:
            print(f"raceresult parse0 jcd={jcd} r={race} sample:{text[:400]}",file=sys.stderr)
            return item,None
        return item,(f"{m.group(1)}-{m.group(2)}-{m.group(3)}",
                     int(m.group(4).replace(",","")))
    with ThreadPoolExecutor(max_workers=2) as ex:  # 403対策: 並列2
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
    return out

def day_stats(races):
    done=[r for r in races if r.get("result")]
    hits=sum(1 for r in done if r.get("hit"))
    stake=len(done)*600
    payout=sum(r["payout"] for r in done if r.get("hit"))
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
    """当日分を履歴へ保存（日付が変わっても過去分を見返せるように）。"""
    if not state.get("date") or not state.get("races"): return
    hist=state.setdefault("history",{})
    hist[state["date"]]={"races":state["races"],"venues":state.get("venues",[]),
                         "water":state.get("water",{}),"updated_at":state.get("updated_at","")}

def write_checkpoint(state, now):
    """state/indexを原子的に書く。timeout killでもworkflowがcommitできる形にする。"""
    snapshot(state)
    tmp=ROOT/"data/state.json.tmp"
    tmp.write_text(json.dumps(state,ensure_ascii=False,indent=1))
    tmp.replace(ROOT/"data/state.json")
    (ROOT/"index.html").write_text(render(state,now))

def score_entries(model, entries, water):
    scored=[]
    for e in entries:
        w=water.get(e["jcd"],{}) if water else {}
        tickets,conf,ana,oana,ana_tags,oana_tags=model.tickets(
            e["venue"],w.get("wind_dir"),w.get("wind_speed"),w.get("wave_cm"),e["racers"])
        scored.append({**{k:e[k] for k in ("jcd","venue","race_no","title","deadline")},
                       "confidence":conf,"tickets":tickets,"ana":ana,"oana":oana,
                       "ana_tags":ana_tags,"oana_tags":oana_tags,
                       "result":None,"payout":None,"hit":None,
                       "ana_hit":None,"oana_hit":None})
    scored.sort(key=lambda x:-x["confidence"])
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
    state=json.loads((ROOT/"data/state.json").read_text())
    params=json.loads((ROOT/"data/model_params.json").read_text())
    model=Model(params)
    log=[]
    # 403サーキットブレーカー: 遮断中はboatrace.jpへ一切投げず、ペナルティ満了を待つ。
    # 遮断のたびに待機を30→60→120分へ倍化(state保持)、成功でリセット。
    blocked_until=state.get("blocked_until")
    circuit_open=False
    try:
        circuit_open=bool(blocked_until) and now<datetime.strptime(blocked_until,"%Y-%m-%d %H:%M").replace(tzinfo=JST)
    except Exception:
        circuit_open=False
    def note_blocked(where):
        mins=min(120,int(state.get("block_backoff_min") or 30))
        state["blocked_until"]=(now+timedelta(minutes=mins)).strftime("%Y-%m-%d %H:%M")
        state["block_backoff_min"]=min(120,mins*2)
        log.append(f"403遮断({where}) {mins}分間boatrace.jp取得を停止し前回値保持")
    def note_success():
        state.pop("blocked_until",None); state["block_backoff_min"]=30
    # 日付が変わる前に前日分を履歴へ退避
    if state.get("date") and state.get("date")!=str(day):
        snapshot(state)
    # 【v6層1】前夜プリ生成分の昇格: ネットワーク無しで当日ページを即成立させる。
    # 水面・払戻の取得が朝に失敗/遅延しても、当日分表示だけは既に公開済みになる。
    promoted=False
    nd=state.get("next_day") or {}
    if state.get("date")!=str(day) and nd.get("date")==str(day) and nd.get("races"):
        state["date"]=str(day); state["races"]=nd["races"]
        state["venues"]=nd.get("venues",[]); state["water"]={}
        state.pop("water_updated_at",None); state["perf_counted_date"]=None
        state["provisional"]=True; state["entries_cache"]=nd.get("entries",[])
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
    _need_next=_nd.get("date")!=str(tomorrow) or (now.hour>=22 and str(_nd.get("prepared_at",""))[11:13] not in ("22","23"))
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
                    "venues":sorted({e['jcd'] for e in ent}),"entries":ent,
                    "prepared_at":now.strftime("%Y-%m-%d %H:%M")}
                log.append(f"翌日プリ生成完了 {tomorrow} {len(ent)}レース")
            except BlockedError:
                state["mbrace_blocked_until"]=(now+timedelta(hours=6)).strftime("%Y-%m-%d %H:%M")
                log.append("mbrace 403: 6時間プリ生成を停止")
            except Exception as e:
                log.append(f"翌日プリ生成は未公開/失敗（次回再試行）: {type(e).__name__}")
            write_checkpoint(state,now)
    # 当日分レース（自信度上位）が無ければBファイルから生成
    if state.get("date")!=str(day) or not state.get("races"):
        try:
            entries=fetch_entries(day)
            log.append(f"Bファイル取得 {len(entries)}レース")
        except Exception as e:
            entries=[]; log.append(f"Bファイル取得失敗: {type(e).__name__}: {e!r}")
        if not entries and state.get("date")!=str(day):
            # 新しい日の出走表が取れない間は前日のレースを残さない。
            # 残すと当日の払戻が前日のレースに誤って付き、実績も壊れる。
            # dateは前日のままにして次回実行で再取得を試みる。
            state["races"]=[]; state["venues"]=[]; state["water"]={}
        if entries:
            # 先に水面なしで当日ページを確定・チェックポイント（朝の公開を水面に依存させない）
            state["date"]=str(day); state["races"]=score_entries(model,entries,{})
            state["venues"]=sorted({e["jcd"] for e in entries})
            state["water"]={}; state["provisional"]=True; state["entries_cache"]=entries
            state["fetch_ok"]=True; state["updated_at"]=now.strftime("%Y-%m-%d %H:%M")
            state["perf_counted_date"]=None
            write_checkpoint(state,now)
            _d0=diag_snapshot()
            try:
                water={} if circuit_open else fetch_water(day,state["venues"])
            except BlockedError:
                water={}; note_blocked("水面")
            log.append(diag_line("水面",_d0))
            if water:
                state["water"]={str(k):v for k,v in water.items()}
                state["water_updated_at"]=now.strftime("%Y-%m-%d %H:%M")
                # 水面込みで再採点（締切前のみ・結果未確定の朝想定）
                if not any(r.get("result") for r in state["races"]):
                    state["races"]=score_entries(model,entries,water)
                    state["provisional"]=False
            write_checkpoint(state,now)
    # 水面更新（当日分がある場合も毎回）。部分取得で取れた場だけ差し替え、
    # 取れなかった場の前回値を消さない。
    water_ok=0
    if state.get("venues"):
        # 負荷軽減: 水面は40分以内の取得値があれば再取得しない
        wu=state.get("water_updated_at")
        fresh_water=False
        try:
            fresh_water=(now-datetime.strptime(wu,"%Y-%m-%d %H:%M").replace(tzinfo=JST))<timedelta(minutes=40) and bool(state.get("water"))
        except Exception:
            fresh_water=False
        if fresh_water:
            water_ok=len(state["venues"])
            log.append("水面は40分以内の取得値を使用")
        else:
            _d0=diag_snapshot()
            try:
                water={} if circuit_open else fetch_water(day,state["venues"])
                if water: note_success()
            except BlockedError:
                water={}; note_blocked("水面")
            log.append(diag_line("水面",_d0))
            water_ok=len(water)
            merged=dict(state.get("water") or {})
            merged.update({str(k):v for k,v in water.items()})
            state["water"]=merged
            if water: state["water_updated_at"]=now.strftime("%Y-%m-%d %H:%M")
            log.append(f"水面取得 {len(water)}/{len(state['venues'])}場")
            # 昇格直後（水面なし採点）は、水面が取れた最初の回に再採点する。
            # ただし結果確定後・昼以降の再採点は買い目が変わるためしない（09:30まで）。
            if (water and state.get("provisional") and state.get("entries_cache")
                    and now.hour*60+now.minute<=570
                    and not any(r.get("result") for r in state.get("races",[]))):
                wmap={int(k):v for k,v in state["water"].items()}
                state["races"]=score_entries(model,state["entries_cache"],wmap)
                state["provisional"]=False
                log.append("水面込みで再採点完了")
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
                 if state.get("date")==str(day) and not r.get("ana")
                 and not r.get("result") and before_deadline(r)]
    if missing_ana and state.get("ana_backfill_date")!=str(day):
        try:
            # entries_cacheがあれば再取得しない。mbrace遮断中も叩かない。
            entries=state.get("entries_cache") or []
            mb=state.get("mbrace_blocked_until")
            if not entries and mb and now<datetime.strptime(mb,"%Y-%m-%d %H:%M").replace(tzinfo=JST):
                raise RuntimeError("mbrace遮断中のため後付け取得を停止")
            if not entries:
                entries=fetch_entries(day)
            by_key={(e["jcd"],e["race_no"]):e for e in entries}
            filled=0
            for r in missing_ana:
                e=by_key.get((r["jcd"],r["race_no"]))
                if not e: continue
                w=(state.get("water") or {}).get(str(r["jcd"]),{})
                _,_,ana,oana,ana_tags,oana_tags=model.tickets(
                    r["venue"],w.get("wind_dir"),w.get("wind_speed"),
                    w.get("wave_cm"),e["racers"])
                r["ana"],r["oana"]=ana,oana
                r["ana_tags"],r["oana_tags"]=ana_tags,oana_tags
                r["ana_hit"]=r["oana_hit"]=None
                filled+=1
            log.append(f"穴・大穴後付け {filled}/{len(missing_ana)}レース")
            if filled==len(missing_ana):
                state["ana_backfill_date"]=str(day)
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
    _d0=diag_snapshot()
    try:
        results={} if circuit_open or state.get("date")!=str(day) else fetch_results(day,wanted)
        if results: note_success()
    except BlockedError:
        results={}; note_blocked("払戻")
    log.append(f"払戻取得 {len(results)}レース")
    log.append(diag_line("払戻",_d0))
    for r in state.get("races",[]):
        got=results.get((r["jcd"],r["race_no"]))
        if got and r.get("result") is None:
            r["result"],r["payout"]=got
            r["hit"]=got[0] in r["tickets"]
            r["ana_hit"]=(got[0]==r.get("ana")) if r.get("ana") else None
            r["oana_hit"]=(got[0]==r.get("oana")) if r.get("oana") else None
    # 全レース確定したら実績へ一度だけ加算（6点×100円換算）
    races=state.get("races",[])
    # 二重加算対策: 加算済み日付を履歴リストで保持（単一値だとstate巻き戻りで再加算しうる）
    counted=set(state.get("perf_counted_dates") or [])
    if state.get("perf_counted_date"): counted.add(state["perf_counted_date"])
    if races and all(r.get("result") for r in races) and str(day) not in counted:
        p=state["performance"]
        p["races"]+=len(races); p["stake"]+=len(races)*600
        p["payout"]+=sum(r["payout"] for r in races if r["hit"])
        p["hits"]+=sum(1 for r in races if r["hit"])
        p["virtual"]=p.get("virtual",0)+len(races)
        # 穴・大穴は本体6点と混ぜず別枠の仮想記録（各1点×100円換算）
        for key in ("ana","oana"):
            shown=[r for r in races if r.get(key)]
            p[key+"_races"]=p.get(key+"_races",0)+len(shown)
            p[key+"_hits"]=p.get(key+"_hits",0)+sum(1 for r in shown if r.get(key+"_hit"))
            p[key+"_payout"]=p.get(key+"_payout",0)+sum(
                r["payout"] for r in shown if r.get(key+"_hit"))
        state["perf_counted_date"]=str(day)
        counted.add(str(day)); state["perf_counted_dates"]=sorted(counted)
    # 何も取得できなかった回は更新時刻を進めない（古い内容を新しく見せない）。
    fetched = bool(promoted or water_ok or results or state.get("date")==str(day) and state.get("races") and any("Bファイル取得" in x and "失敗" not in x for x in log))
    state["fetch_ok"]=fetched
    if fetched:
        state["updated_at"]=now.strftime("%Y-%m-%d %H:%M")
    if not state.get("provisional"): state.pop("entries_cache",None)
    if (state.get("next_day") or {}).get("date","9999")<=str(day): state.pop("next_day",None)
    state["log"]=log
    write_checkpoint(state,now)
    adir=ROOT/"archive"; adir.mkdir(exist_ok=True)
    for d,hd in sorted(state.get("history",{}).items()):
        (adir/f"{d}.html").write_text(render(state,now,archive_date=d))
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
        rows+=(f"<div class='venue'><a href='archive/{d}.html'><b>{d}</b></a> "
               f"{st['done']}レース確定 的中{st['hits']} 回収率{st['rec']:.1f}%"
               f"（投資¥{st['stake']:,} 払戻¥{st['payout']:,}）{ana_txt}</div>")
    return f"<h2>日別アーカイブ</h2><p class='sub'>過去の自信度レースと実績を日付ごとに見返せます（6点×100円換算）。</p>{rows}"

def render(state,now,archive_date=None):
    if archive_date:
        hd=state.get("history",{}).get(archive_date,{})
        state={**state,"date":archive_date,"races":hd.get("races",[]),
               "venues":hd.get("venues",[]),"water":hd.get("water",{}),
               "updated_at":hd.get("updated_at",state.get("updated_at","")),"fetch_ok":True}
    p=state["performance"]
    rec=100*p["payout"]/p["stake"] if p["stake"] else 0
    hitr=100*p["hits"]/p["races"] if p["races"] else 0
    def ana_stat(key,label):
        n=p.get(key+"_races",0); h=p.get(key+"_hits",0)
        if not n: return f"{label} 仮想記録はまだありません"
        return (f"{label} 仮想記録{n}レース 的中{h}（{100*h/n:.1f}%）"
                f"払戻¥{p.get(key+'_payout',0):,}（1点×100円換算）")
    ana_note=(f"🎯穴・💥大穴は買い目6点とは別のおまけ提示です。"
              f"過去検証の的中率は穴約2.5%・大穴約0.5%で、回収率は100%未満です。"
              f"{ana_stat('ana','穴')}／{ana_stat('oana','大穴')}。")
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
    stamp=(ROOT/"data/stamp_b64.txt").read_text().strip()
    races=state.get("races",[])
    top10={id(r) for r in sorted(races,key=lambda x:-x["confidence"])[:10]}
    maxconf=max((r["confidence"] for r in races),default=1) or 1
    cards=""
    for r in races:
        res=f"結果 {r['result']} {'払戻¥'+format(r['payout'],',') if r['hit'] else '外れ'}" if r.get("result") else "結果待ち"
        img=(f"<div class='stampwrap'><img class='stamp' src='data:image/png;base64,{stamp}' alt='的中'>"
             f"<div class='stampamt'>¥{r['payout']:,}</div></div>") if r.get("hit") else ""
        chips="".join(f"<span class='chip'>{t}</span>" for t in r["tickets"])
        gold=" gold" if id(r) in top10 else ""
        topbadge="<span class='topbadge'>自信度 上位10</span>" if gold else ""
        bar=min(100,max(4,round(100*r["confidence"]/maxconf)))
        # 穴・大穴チップ（おまけ提示）と的中強調
        def tag_spans(tags):
            return "".join(f"<span class='atag'>{html.escape(t)}</span>" for t in tags or [])
        ana_row=""
        if r.get("ana") or r.get("oana"):
            ana_row="<div class='anachips'>"
            if r.get("ana"):
                ana_row+=f"<span class='ana'>🎯 穴 {r['ana']}</span>{tag_spans(r.get('ana_tags'))}"
            if r.get("oana"):
                ana_row+=f"<span class='oana'>💥 大穴 {r['oana']}</span>{tag_spans(r.get('oana_tags'))}"
            ana_row+="</div>"
        ana_banner=""
        if r.get("ana_hit"):
            ana_banner+=f"<div class='anahit'>🎯 穴的中！ ¥{r['payout']:,}</div>"
        if r.get("oana_hit"):
            ana_banner+=f"<div class='oanahit'>💥 大穴的中！！ ¥{r['payout']:,}</div>"
        hitcls=(" oanahitcard" if r.get("oana_hit")
                else " anahitcard" if r.get("ana_hit") else "")
        cards+=(f"<div class='card{gold}{hitcls}'><div class='cardmain'>"
                f"<div class='cardhead'><span class='deadline'>{r.get('deadline') or '未取得'} 締切</span> "
                f"<b>{r['venue']}</b> <span class='rno'>{r['race_no']}R</span> {topbadge}"
                f"<span class='conf'><small>自信度</small><b>{r['confidence']:.3f}</b></span></div>"
                f"<div class='bar'><span style='width:{bar}%'></span></div>"
                f"<div class='title'>{html.escape(r.get('title') or '')}</div>"
                f"<div class='chips'>{chips}</div>{ana_row}{ana_banner}"
                f"<div class='res'>{res}</div></div>{img}</div>")
    if not cards: cards="<p>当日の自信度レースは未取得です。</p>"
    # 障害対策: 更新が止まったら閲覧者にも分かるよう、表示時刻との差で警告を出す
    stale_script = "" if archive_date else (
        "<script>(function(){"
        f"var upd=new Date('{state['updated_at'][:10]}T{state['updated_at'][11:16]}:00+09:00');"
        "var now=new Date();"
        "var jst=new Date(now.getTime()+(now.getTimezoneOffset()+540)*60000);"
        "var age=(now-upd)/60000;"
        "var daytime=jst.getHours()>=6&&jst.getHours()<22;"
        "if(daytime&&age>30){var d=document.createElement('p');d.className='warn';"
        "d.textContent='⚠️ 自動更新が止まっている可能性があります（最終更新 '+Math.floor(age)+'分前）。表示は古い場合があります。';"
        "document.querySelector('.wrap').prepend(d);}})();</script>")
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
.chip{{display:inline-block;background:#f2f7fa;border:1px solid #c9d8e2;border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:700}}
.res{{font-size:14px;color:#42586a}}
.anachips{{margin:2px 0 6px}}
.ana{{display:inline-block;border:1.5px solid #7b3fa0;color:#7b3fa0;background:#f7f0fb;border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:800}}
.oana{{display:inline-block;border:1.5px solid #c0392b;color:#c0392b;background:linear-gradient(135deg,#fdf3d7,#fdecea);border-radius:9px;padding:3px 12px;margin:2px 4px 2px 0;font-weight:800}}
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
</style></head><body>
<div class="hero"><div class="inner">
<h1>ボート日和 <span class="badge">お試し公開中</span></h1>
<p>全国の開催場の水面コンディションと、その日の自信度上位レースをまとめた個人用の道具です。自分用に作ったものを、無料でお試し公開しています。</p>
<span class="pill">{'アーカイブ '+archive_date if archive_date else '本日の開催 '+str(len(state.get('venues',[])))+'場'}</span><span class="pill">更新: {state['updated_at']} JST</span><span class="pill">6時〜22時に15分ごとに自動更新</span>
</div></div>
<div class="wrap">
{'' if state.get('fetch_ok',True) else '<p class="warn">⚠️ 公式データを取得できていないため、表示は前回取得時点のものです。</p>'}
{ '<p class="warn">水面データ取得前の暫定表示です。水面が取れ次第、自信度・買い目を再計算します。</p>' if state.get('provisional') else ''}
<h2>これまでの実績</h2>
<p class="sub">正直に、盛らずに公開しています</p>
<div class="stats">
<div class="stat"><b>{p['races']}</b><span>対象レース</span></div>
<div class="stat"><b>{rec:.1f}%</b><span>回収率</span></div>
<div class="stat"><b>{hitr:.1f}%</b><span>的中率</span></div>
</div>
<div class="note">※ この{p['races']}レースには<b>仮想記録{p.get('virtual',0)}レース</b>が含まれます。投資¥{p['stake']:,} 払戻¥{p['payout']:,}（6点×100円換算）。回収率は<b>100%を超えていません</b>。2026-12-12までは実購入＋仮想65レース、2026-12-13以降は自信度上位レースの仮想記録（6点×100円換算）を加算します。</div>
<div class="note">{ana_note}</div>
<h2>自信度上位レース（{state.get('date','')}）</h2>
<p class="sub">買い目は選別6点。金色の枠は本日とくに自信度が高い上位10レースです。🎯穴・💥大穴はおまけ提示です。</p>
{cards}
<h2>全24場 水面</h2>{venue_rows}
{archive_section(state,archive_date)}
<details><summary>データの根拠（エビデンス）</summary>
<p>出走表は公式Bファイル、水面・払戻はboatrace.jp公式ページから取得。自信度は勝率・当地勝率・
モーター2連率・級別・艇番・会場イン強さ・風波・仕掛け型から120通りを順位付けし、土台3点＋
選別遊び3点、自信度＝1位と6位のスコア差。過去約5.6万レースの後半検証で自信度上位25%は
的中率約37.9%・回収率約75.8%（100%未満）。🎯穴は順位7〜20位で頭が土台と違う最上位1点
（過去検証 的中率約2.5%・平均払戻約2,610円）、💥大穴は21〜60位で頭5/6号艇の最上位1点
（的中率約0.5%・平均払戻約21,981円）。どちらも回収率は100%未満のおまけ提示で、
実績は本体6点と混ぜず別枠の仮想記録にしています。
取得できない項目は「未取得」と表示し推測しません。</p></details>
<p><small>免責: 無料・個人利用のお試し公開です。ノンクレームでお願いします。的中・利益は保証しません。
参考にする場合は自己責任で。連絡先: muse-r2l2@muse.ai（鬼徹）</small></p>
</div>{stale_script}</body></html>"""

if __name__=="__main__":
    main()
