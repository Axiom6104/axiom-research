"""Adaptive (exact) region refinement for shape families at level <= LMAX.

For a shape with exponents e_i >= 1, start from the region "all e_i >= 1" and recursively
split mixed regions (whose exact level range straddles LMAX) by fixing one unbounded
exponent at its current threshold t and raising its threshold to t+1.  Level ranges use the
sympy-free exact core (level_range2 of level3_closure_verify2.py).  Output: the valid
regions (whole region has level <= LMAX), with a rigorous weight bound per region by
subadditivity (wt(v) <= sum of weights of the coefficients of v as a polynomial in the
unbounded P_i).  A cap on thresholds (TCAP) reports regions that would not resolve.

Usage: python experiments/python/regions_adaptive.py LMAX SHAPE [SHAPE ...]
"""
import re
import sys
import time
from fractions import Fraction

src = open("experiments/python/level3_closure_verify2.py").read().split("# ---------------- run the enumeration")[0]
exec(src)

TCAP = 40


def weight_bound(shape, pat):
    p = len(pat)
    large = [i for i, c in enumerate(pat) if c is None]
    idx = {i: j for j, i in enumerate(large)}
    n = max(1, len(large))
    v = parse(shape, lambda i: Poly(n) if i is None else
              (Poly.const(n, 2 ** pat[i]) if pat[i] is not None else Poly.var(n, idx[i], 1)))
    return sum(bin(int(c)).count("1") for c in v.t.values())


def refine(shape, LMAX):
    p = shape.count("P")
    stack = [(tuple([None] * p), tuple([1] * p))]
    valid, unresolved, n_eval = [], [], 0
    while stack:
        pat, Ts = stack.pop()
        n_eval += 1
        lmin, lmax = level_range2(shape, pat, Ts)
        if lmin > LMAX:
            continue
        if all(c is not None for c in pat) or lmax <= LMAX:
            valid.append((pat, Ts))
            continue
        # mixed: split the unbounded variable with the smallest threshold
        cand = [i for i, c in enumerate(pat) if c is None]
        i = min(cand, key=lambda j: Ts[j])
        if Ts[i] >= TCAP:
            unresolved.append((pat, Ts))
            continue
        q = list(pat); q[i] = Ts[i]
        stack.append((tuple(q), Ts))
        T2 = list(Ts); T2[i] += 1
        stack.append((pat, tuple(T2)))
    return valid, unresolved, n_eval


if __name__ == "__main__":
    LMAX = int(sys.argv[1])
    tot_valid = tot_eval = 0
    wmax = 0
    for sh in sys.argv[2:]:
        t0 = time.time()
        valid, unres, ne = refine(sh, LMAX)
        wb = max((weight_bound(sh, pat) for pat, Ts in valid), default=0)
        wmax = max(wmax, wb)
        tot_valid += len(valid); tot_eval += ne
        print(f"{sh:45s} valid regions {len(valid):6d}  evaluated {ne:7d}  unresolved {len(unres)}  "
              f"max weight bound {wb}  {time.time() - t0:.1f}s", flush=True)
    print(f"TOTAL valid regions {tot_valid}, evaluated {tot_eval}, max weight bound {wmax}")
