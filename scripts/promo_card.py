#!/usr/bin/env python3
"""展開イメージ静止画カード生成（宣伝用）。
state.jsonの1レースから、艇スコア順（=1着確率順）の並びと確率バーを描く。
展開の正確さを装うものではなく、モデルの評価順を示す模式図。
使い方: python3 scripts/promo_card.py [venue race_no] [out.png]
"""
import json, re, sys
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent.parent
BOAT_COLORS = [(255,255,255),(40,40,40),(200,40,40),(40,90,200),(230,200,40),(40,160,80)]

def font(size, bold=True):
    for path in ("/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc",
                 "/usr/share/fonts/opentype/noto/NotoSerifCJK-Bold.ttc"):
        if Path(path).exists():
            return ImageFont.truetype(path, size)
    return ImageFont.load_default()

def main():
    state = json.loads((ROOT/"data/state.json").read_text())
    races = [r for r in state.get("races", []) if r.get("win_prob")]
    if not races:
        print("win_prob付きレースがありません"); return 1
    race = races[0]
    if len(sys.argv) >= 3:
        venue, rno = sys.argv[1], int(sys.argv[2])
        race = next((r for r in races if r["venue"]==venue and r["race_no"]==rno), race)
    out = sys.argv[3] if len(sys.argv) >= 4 else "/tmp/promo-card.png"
    W,H = 1200,900
    img = Image.new("RGB",(W,H),(250,246,235)); d = ImageDraw.Draw(img)
    d.rectangle([0,0,W,150], fill=(20,90,110))
    d.text((50,35), f"{race['venue']} {race['race_no']}R  展開イメージ", font=font(56), fill=(255,255,255))
    sub = f"締切{race.get('deadline','')}  {re.sub(r'^[^\u3040-\u30ff\u4e00-\u9fff]+','',race.get('are_band') or '')}"
    if race.get("in_lose") is not None:
        sub += f"  1号艇が敗れる確率 約{race['in_lose']*100:.0f}%"
    d.text((50,105), sub, font=font(32), fill=(255,230,160))
    order = sorted(range(6), key=lambda i:-race["win_prob"][i])
    y = 200
    for rank,i in enumerate(order):
        p = race["win_prob"][i]
        d.ellipse([60,y,140,y+80], fill=BOAT_COLORS[i], outline=(60,60,60), width=3)
        d.text((88,y+18), str(i+1), font=font(44), fill=(0,0,0) if i in (0,4) else (255,255,255))
        d.text((170,y+8), f"{i+1}号艇  1着確率 約{p*100:.0f}%", font=font(38), fill=(40,40,40))
        d.rectangle([170,y+58,170+int(900*p),y+78], fill=(26,127,140))
        y += 105
    d.text((50,H-60), "ボート日和（無料・個人利用）モデル評価順の模式図。的中保証ではありません。",
           font=font(26), fill=(110,110,110))
    img.save(out); print(out); return 0

if __name__ == "__main__":
    raise SystemExit(main())
