"""Exact case-check for the EXTENSION of Theorem A (AX-IC-0004) to
    L_3(r) for r <= 12   and   L_5(r) for r <= 7,
assuming Zhang's Corollary 2 (weight >= 3  =>  level >= 2) and Corollary 4
(weight >= 5  =>  level >= 3), both published (INTEGERS 24 (2024) A109).

Same induction as Theorem A.  New ingredient: the case Lambda(y) = 3 (y = 2), i.e.
x = 2^s q - 2 with ||x||_2 <= s + K + 3, needs level(x) >= 4:
  * s >= 2: x = 2 (mod 4), so the optimal root split is a sum x = a + b, b <= a, b < 16,
    a = 2^s q - 2 - b, and level(a) >= 4 - ||b||_2 is needed:
      b = 2 -> level(a) >= 3  <=  wt(a) >= 5 (Cor 4)
      b = 4 -> level(a) >= 2  <=  wt(a) >= 3 (Cor 2)
      b >= 6 -> trivial (||b|| >= 3 and level >= 1 always).
    Weights wt(2^s q - d) for s >= s1 are bounded below by wt(q - 1) (bit-disjointness,
    Lemma 2.3 generalized); finitely many small s are checked by exact values.
  * s = 1: x = 2q - 2 is a single number; its level is computed exactly.
"Exact values" come from the validated reference/pruned implementation (lcomplexity.py),
so the s-small checks are computer-assisted (and are to be formalized separately).

Usage: python verification/check_ax_ic_0006_ext.py
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
from lcomplexity import lcomplexity_pruned  # noqa: E402

W = lambda v: bin(v).count("1")  # noqa: E731
M = lambda n: (n - 1).bit_length() - 1  # noqa: E731
clog = lambda y: (y - 1).bit_length()  # noqa: E731
TMAX = 1 << 21
F = lcomplexity_pruned(2, TMAX)  # exact ||2t||_2, t <= 2^21  (n <= 4.2e6)
C2 = lambda n: F[n // 2]  # noqa: E731


def min_weight(q, d, s_from):
    """Lower bound for wt(2^s q - d) over all s >= s_from (d even, d >= 2).

    For 2^s >= 2*d:  2^s q - d = 2^s (q-1) + (2^s - d) with 0 <= 2^s - d < 2^s, so
    wt = wt(q-1) + wt(2^s - d) >= wt(q-1) + 1.  Smaller s are computed directly."""
    best = W(q - 1) + 1
    s = s_from
    while (1 << s) < 2 * d:
        best = min(best, W((q << s) - d))
        s += 1
    return best


def level(n):
    return C2(n) - M(n)


def check(p, c, R):
    out = []
    for r in range(1, R + 1):
        q = p ** r
        K = q.bit_length() - 1
        Rr = c * r
        Ymax = 2 ** Rr // q
        for y in range(2, Ymax + 1, 2):
            assert 2 * (q - 2 ** K) > y
            Lam = Rr - 1 - clog(y) - K
            if Lam <= 0:
                continue
            if Lam in (1, 2):
                need = {1: 3, 2: 5}[Lam]
                mw = min_weight(q, y, 1)
                if mw < need:
                    # fall back to exact level of the finitely many small-s numbers
                    bad = [s for s in range(1, 8) if W((q << s) - y) < need]
                    for s in bad:
                        x = (q << s) - y
                        assert 2 * x <= 2 * TMAX, "number out of exact range"
                        if not level(x) >= Lam + 1:
                            return out + [(r, f"FAIL y={y} Lam={Lam} s={s}")]
                out.append((r, y, Lam, "weight", mw))
                continue
            if Lam == 3 and y % 4 == 2:
                # s = 1: exact level of 2q - y
                x1 = 2 * q - y
                assert x1 // 2 <= TMAX
                if level(x1) < 4:
                    return out + [(r, f"FAIL s=1 x={x1} level={level(x1)}")]
                # s >= 2: sum split x = a + b, b < 16
                assert (q << 2) - y - 16 > (1 << (2 + K)), "M(a) = s + K fails at s = 2"
                for b in range(2, 16, 2):
                    nb = Lam + 1 - C2(b)  # level needed for a
                    if nb <= 1:
                        continue
                    need = {2: 3, 3: 5}[nb]
                    mw = min_weight(q, y + b, 2)
                    if mw < need:
                        bad = [s for s in range(2, 8) if W((q << s) - y - b) < need]
                        for s in bad:
                            a = (q << s) - y - b
                            if a // 2 > TMAX or level(a) < nb:
                                return out + [(r, f"FAIL y={y} b={b} s={s}")]
                out.append((r, y, Lam, "mod4-sum", "ok"))
                continue
            return out + [(r, f"METHOD STOPS y={y} Lam={Lam}")]
    return out


if __name__ == "__main__":
    for p, c, R in ((3, 2, 13), (5, 3, 8)):
        res = check(p, c, R)
        stops = [x for x in res if isinstance(x[1], str)]
        okr = max([x[0] for x in res if not isinstance(x[1], str)] + [0])
        print(f"p={p}: last entries {res[-4:]}")
        print(f"  first stop: {stops[0] if stops else None}")
