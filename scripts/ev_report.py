#!/usr/bin/env python3
"""EVフィルタ検証の集計。

入力: ev-log.jsonl（1行=1レース。ev_harvest.py が公開stateから収穫）
各行: {date,jcd,venue,race_no,deadline,confidence,ev_at,
       rows:[[kind,ticket,odds,model_prob],...], result, payout}
payout は ¥100券あたり払戻（state.json の payout と同じ単位）。

EV = model_prob × odds。閾値別に「EV>閾値の買い目だけ¥100ずつ買った場合」の
件数・的中・回収率を出す。結果未確定・オッズ/確率欠落の行は除外し件数を明示。
"""
import json
import sys
from pathlib import Path

THRESHOLDS = [0.0, 0.8, 1.0, 1.1, 1.2, 1.5]
KINDS = ["main", "ana", "oana"]


def load(path):
    recs = []
    p = Path(path)
    if not p.exists():
        return recs
    for line in p.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            recs.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    return recs


def report(recs):
    done = [r for r in recs if r.get("result") and r.get("result") != "VOID"]
    void = [r for r in recs if r.get("result") == "VOID"]
    pending = [r for r in recs if not r.get("result")]
    dates = sorted({r.get("date") for r in recs if r.get("date")})
    print(f"記録レース {len(recs)}（確定 {len(done)} / 未確定 {len(pending)} / 中止等 {len(void)}）"
          f" 期間 {dates[0] if dates else '-'}〜{dates[-1] if dates else '-'}")
    for kind in KINDS + ["all"]:
        rows = []
        missing = 0
        for r in done:
            for row in r.get("rows") or []:
                k, ticket, odds, prob = (row + [None] * 4)[:4]
                if kind != "all" and k != kind:
                    continue
                if not isinstance(odds, (int, float)) or not isinstance(prob, (int, float)):
                    missing += 1
                    continue
                hit = ticket == r.get("result")
                rows.append((prob * odds, hit, (r.get("payout") or 0) if hit else 0))
        print(f"\n[{kind}] 確定買い目 {len(rows)}（オッズ/確率欠落 {missing}）")
        print("  閾値EV>  件数  的中  的中率   投資     払戻   回収率")
        for th in THRESHOLDS:
            sel = [x for x in rows if x[0] > th]
            n = len(sel)
            hits = sum(1 for x in sel if x[1])
            stake = n * 100
            pay = sum(x[2] for x in sel)
            rec = f"{100 * pay / stake:6.1f}%" if stake else "     -"
            hr = f"{100 * hits / n:5.1f}%" if n else "    -"
            print(f"  {th:5.1f}  {n:5d} {hits:5d}  {hr}  {stake:7d} {pay:8.0f}  {rec}")


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else str(
        Path(__file__).resolve().parent / "ev-log.jsonl")
    report(load(path))
