"""Bounded search for an EARLIER counterexample to Zhang's Conjecture 2 (AX-IC-0006).

Targets n = 2^s p^r with s >= r (i.e. 2^m (2p)^r, m = s - r) for p=3, r=10..15 and
p=5, r=6..9, m = 0..MMAX.  A heuristic upper bound below s + c r would be a certified
counterexample (re-verified by the independent evaluator).  Finding none is NOT evidence
of truth beyond this search budget.

Usage: python experiments/python/ub_first_failure.py TABLE_1e9.bin [MMAX] [DEPTH] [YMAX]
"""
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
sys.path.insert(0, str(ROOT / "verification"))
from ub_search import UBSearch  # noqa: E402
from verify_certificates import evaluate  # noqa: E402


def main():
    table = sys.argv[1]
    MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    DEPTH = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    YMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 32
    S = UBSearch(table, ymax=YMAX, depth=DEPTH)
    t0 = time.time()
    for p, c, rs in ((3, 2, range(10, 16)), (5, 3, range(6, 10))):
        for r in rs:
            for m in range(0, MMAX + 1):
                s = m + r
                n = 2 ** s * p ** r
                cost, how = S.ub(n)
                tag = ""
                if how is not None and cost < s + c * r:
                    e = S.expr(n)
                    v, k = evaluate(e)
                    assert v == n and k == cost
                    tag = "  <-- CERTIFIED SAVING"
                print(f"p={p} r={r} m={m}: UB={cost if how else None} conj={s + c * r}{tag}  [{time.time() - t0:.0f}s]",
                      flush=True)


if __name__ == "__main__":
    main()
