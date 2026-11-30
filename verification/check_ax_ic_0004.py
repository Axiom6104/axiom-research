"""Exact case-check for the proof of AX-IC-0004 (proofs/informal/AX-IC-0004_two_complexity.md).

Claim L_p(r), for an odd prime p, c = ||2p||_2 - 1, and r >= 1:
        ||2^s p^r||_2 >= s + c r     for every s >= 1.

The proof is by induction on r and, for fixed r, on a minimal counterexample s.
Product case: handled for every r by the induction hypothesis (no computation).
Sum case n = x + y with x >= y: forces y <= 2^(cr) / p^r and
    level(x) := ||x||_2 - M(x) <= Lb(y) := c r - 1 - ||y||_2 - K,   K = floor(log2 p^r),
valid whenever 2 (p^r - 2^K) > y (then M(x) = s + K for every s >= 1).
The case is closed if
    Lb <= 0                                   (level >= 1 always), or
    Lb == 1 and weight(x) >= 3 for every s>=1 (Zhang Prop 3: level 1 => weight <= 2), or
    Lb == 2 and weight(x) >= 5 for every s>=1 (Zhang Prop 4 / Cor 3: level 2 => weight <= 4).
Everything here is exact integer arithmetic.  ||y||_2 for small y is computed by
the validated l-complexity reference implementation.

Usage: python verification/check_ax_ic_0004.py
"""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
from lcomplexity import lcomplexity_reference  # noqa: E402

W = lambda v: bin(v).count("1")  # noqa: E731


def min_weight_over_s(p, r, y):
    """min over s >= 1 of weight(2^s p^r - y), exactly.

    Write y = 2^j u, u odd.  For s >= j + t0 the value is
    2^j (2^t p^r - u) with t = s - j, and for 2^t >= u,
    2^t p^r - u = 2^t (p^r - 1) + (2^t - u)  (no carries: 2^t - u < 2^t),
    so weight = weight(p^r - 1) + weight(2^t - u) >= weight(p^r - 1) + [u > 1 or t > 0 ...].
    We take the lower bound weight(p^r - 1) for all t with 2^t >= u and compute the
    finitely many remaining s directly.
    """
    q = p ** r
    j = (y & -y).bit_length() - 1
    u = y >> j
    t0 = max(0, (u - 1).bit_length())  # smallest t with 2^t >= u
    best = W(q - 1)  # lower bound valid for all t >= t0 (exact at t = 0 when u = 1)
    for s in range(1, j + t0 + 1):
        x = (q << s) - y
        assert x > 0
        best = min(best, W(x))
    return best


def check(p, R):
    f2 = lcomplexity_reference(2, 64)  # ||2t||_2 for t <= 64
    c2 = lambda v: f2[v // 2]  # noqa: E731
    c = c2(2 * p) - 1
    print(f"p={p}: c = ||2p||_2 - 1 = {c}")
    ok_upto = 0
    for r in range(1, R + 1):
        q = p ** r
        K = q.bit_length() - 1
        Ymax = (2 ** (c * r)) // q
        status = "ok"
        details = []
        for y in range(2, Ymax + 1, 2):
            assert 2 * (q - 2 ** K) > y, (p, r, y)
            Lb = c * r - 1 - c2(y) - K
            if Lb <= 0:
                details.append(f"y={y}:Lb={Lb}")
                continue
            mw = min_weight_over_s(p, r, y)
            need = {1: 3, 2: 5}.get(Lb)
            if need is None:
                status = f"METHOD STOPS (y={y}, Lb={Lb} would need a level-{Lb} classification; not a counterexample)"
                break
            if mw < need:
                status = f"METHOD STOPS (y={y}, Lb={Lb}, min weight {mw} < {need})"
                break
            details.append(f"y={y}:Lb={Lb},minw={mw}>={need}")
        print(f"  r={r}: K={K}, y_max={Ymax}, {status}; " + "; ".join(details))
        if status != "ok":
            break
        ok_upto = r
    print(f"  => L_{p}(r) established (given Zhang Prop 3/4) for 1 <= r <= {ok_upto}")
    return c, ok_upto


if __name__ == "__main__":
    check(3, 12)
    check(5, 8)
