"""Exact case-check extending AX-IC-0006 (exact values of ||2^s p^r||_2) one step further,
using in addition the hypothesis

    (T3)  for even n:  wt(n) >= 9  =>  level(n) >= 4,

which follows from Thurber (Pacific J. Math. 49 (1973) 229-242: nu(n) >= 9 => l(n) >= lambda(n)+4)
together with l(n) <= ||n||_2 (formally verified: chainLen_le_C2), since for n not a power of 2,
M(n) = lambda(n).  (T3) is a published theorem but is NOT formalized here, so results that
use it are CONDITIONAL on Thurber's theorem.

Induction as in Theorem A / check_ax_ic_0006_ext.py.  For each sum case y with
Lambda = c r - 1 - ceil(log2 y) - K > 0 we need level(x) >= Lambda + 1 for x = 2^s q - y:
  * Lambda in {1,2,3}: by weight: wt(x) >= 3 / 5 / 9 (Cor 2 / Cor 4 / T3).
  * Lambda in {3,4}, y = 2 (mod 4) (Lambda = 3 only if the weight test fails):
      - s = 1: exact level of x = 2q - y;
      - s >= 2: x = 2 (mod 4) forces a sum split x = a + b, b <= a, and the bound
        (sum_yN with B = s+K+Lambda+1) gives b < 2^(Lambda+1) and a > 2^(s+K);
        need level(a) >= Lambda + 1 - ||b||_2, by weight thresholds {2:3, 3:5, 4:9}.
  * otherwise: the method stops.
Weights wt(2^s q - d) for large s are bounded below by wt(q-1)+1 (bit-disjointness);
small s are checked exactly via weights, or exact levels when needed.

Usage: python verification/check_ax_ic_0006_thurber.py
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
from lcomplexity import lcomplexity_pruned  # noqa: E402

W = lambda v: bin(v).count("1")  # noqa: E731
M = lambda n: (n - 1).bit_length() - 1  # noqa: E731
clog = lambda y: (y - 1).bit_length()  # noqa: E731
TMAX = 1 << 24
F = lcomplexity_pruned(2, TMAX)
C2 = lambda n: F[n // 2]  # noqa: E731
THRESH = {1: 3, 2: 5, 3: 9}  # level >= L+1  <=  wt >= THRESH[L]
used = {"exact_levels": 0, "T3_uses": 0}


def level(n):
    assert n // 2 <= TMAX, f"number {n} out of exact range"
    used["exact_levels"] += 1
    return C2(n) - M(n)


def weight_case(q, d, s_from, need_level):
    """Show level(2^s q - d) >= need_level for all s >= s_from.  Returns None or failure."""
    if need_level <= 1:
        return None
    thr = THRESH[need_level - 1]
    if thr == 9:
        used["T3_uses"] += 1
    if W(q - 1) + 1 < thr:
        return f"wt(q-1)+1 = {W(q - 1) + 1} < {thr} for d={d}"
    s = s_from
    while (1 << s) < 2 * d:
        x = (q << s) - d
        if W(x) < thr and level(x) < need_level:
            return f"FAIL d={d} s={s}"
        s += 1
    return None


def check(p, c, R):
    log = []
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
            if Lam <= 3:
                f = weight_case(q, y, 1, Lam + 1)
                if not f:
                    log.append((r, y, Lam, "weight"))
                    continue
                if not (Lam == 3 and y % 4 == 2):
                    return log, (r, y, Lam, f)
            if Lam in (3, 4) and y % 4 == 2:
                x1 = 2 * q - y
                if x1 // 2 > TMAX:
                    return log, (r, y, Lam, f"s=1 number {x1} out of exact range")
                if level(x1) < Lam + 1:
                    return log, (r, y, Lam, f"FAIL s=1 level={level(x1)}")
                bmax = 1 << (Lam + 1)
                assert (q << 2) - y - bmax > (1 << (2 + K)), "a > 2^(s+K) fails"
                for b in range(2, bmax, 2):
                    f = weight_case(q, y + b, 2, Lam + 1 - C2(b))
                    if f:
                        return log, (r, y, Lam, f"b={b}: {f}")
                log.append((r, y, Lam, "mod4-sum"))
                continue
            return log, (r, y, Lam, "METHOD STOPS")
    return log, None


if __name__ == "__main__":
    for p, c, R in ((3, 2, 16), (5, 3, 10)):
        log, stop = check(p, c, R)
        okr = max([e[0] for e in log if stop is None or e[0] < stop[0]] + [0])
        print(f"p={p}: L_p(r) verified for r <= {okr if stop else R}; stop: {stop}")
        print(f"  cases at the last two r: {[e for e in log if e[0] >= okr - 1][-12:]}")
    print("usage counts:", used)
