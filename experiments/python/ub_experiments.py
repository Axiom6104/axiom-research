"""Reproduce the heuristic upper-bound run of 2026-11-30 (results/2026-11-30-asymptotic-search.md).

Configuration: UBSearch(ymax=16, depth=2) over the exact table for even n <= 2e9.
For each target 2*p^r it prints the bound for ||2 p^r||_2 and the implied bound
||(2p)^r||_2 <= ||2 p^r||_2 + (r - 1).  Every bound is re-verified by the independent
evaluator before it is printed.  Runtime about 6 minutes; peak RSS about 0.9 GB (M1).

Usage: python experiments/python/ub_experiments.py TABLE_1e9.bin
       (TABLE produced by: build/lcomplexity 2 1000000000 TABLE_1e9.bin)
"""
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
sys.path.insert(0, str(ROOT / "verification"))
from ub_search import UBSearch  # noqa: E402
from verify_certificates import evaluate  # noqa: E402

TARGETS = ((3, 2, (19, 20, 24, 32, 40, 48, 64)), (5, 3, (13, 14, 15, 20, 30, 40)))


def main():
    S = UBSearch(sys.argv[1], ymax=16, depth=2)
    best = {}
    for p, c, rs in TARGETS:
        for r in rs:
            t = time.time()
            n = 2 * p ** r
            cost, how = S.ub(n)
            if how is None:
                print(f"p={p} r={r}: no bound within budget", flush=True)
                continue
            e = S.expr(n)
            v, k = evaluate(e)
            assert v == n and k == cost
            ratio = (cost + r - 1) / r
            print(f"p={p} r={r}: ||2*{p}^r|| <= {cost} (conj {1 + c * r}); "
                  f"||{2 * p}^r|| <= {cost + r - 1} = {ratio:.4f} r  {time.time() - t:.1f}s", flush=True)
            if p not in best or ratio < best[p][0]:
                best[p] = (ratio, r, cost, e)
    print("best:", {k: v[:3] for k, v in best.items()})


if __name__ == "__main__":
    main()
