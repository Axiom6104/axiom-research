"""Symbolic closure for AX-IC-0010, product case (2+P) * S (level-1 factor).

For each valid source region with >= 1 unbounded exponent and an unlisted skeleton
(see level3_symbolic_scope.py), find a LISTED shape instance family that equals it:
  1. sample the source at a base point and at base + unit steps in each unbounded exponent;
  2. look up candidate listed instances with the same odd part and level <= source level;
  3. fit an affine map  target exponents = a + B x  and a shift  delta = d0 + d.x;
  4. VERIFY rigorously: polynomial identity  target(z) == 2^delta * source(z)  in z_i = 2^x_i
     (sympy), target exponents >= 1 on the region, and level_t - level_s = k_t - k_s - delta
     <= 0 on the region (affine: coefficients <= 0 and value at the corner <= 0).
Steps 1-3 are heuristic search; only step 4 is trusted.  Regions not closed are reported.

Usage: python experiments/python/level3_symbolic_close.py [E2=20]
"""
import itertools
import re
import sys
from collections import defaultdict

import sympy as sp

exec(open("experiments/python/level3_symbolic_scope.py").read().split("TY = 9")[0])

E2 = int(sys.argv[1]) if len(sys.argv) > 1 else 20
M_ = lambda v: (v - 1).bit_length() - 1  # noqa: E731
odd = lambda v: v >> ((v & -v).bit_length() - 1)  # noqa: E731


def compile_shape(sh):
    p = sh.count("P")
    t = sh
    for i in range(p):
        t = t.replace("P", f"(2**e[{i}])", 1)
    return compile(t, "<s>", "eval"), p, len(re.findall(r"2", sh))


LOOK = defaultdict(list)
for sh in sorted(LISTED):
    code, p, lit = compile_shape(sh)
    for e in itertools.product(range(1, E2 + 1), repeat=p):
        v = eval(code)
        k = lit + sum(e)
        lv = k - M_(v)
        if lv <= 3:
            LOOK[odd(v)].append((sh, e, k, v))
print("lookup odd parts:", len(LOOK))


def value_cost(sh, e):
    code, p, lit = compile_shape(sh)
    v = eval(code)
    return v, lit + sum(e)


def try_close(shape, pat, T):
    p = len(pat)
    large = [i for i, c in enumerate(pat) if c is None]
    base = [c if c is not None else T + 2 for c in pat]
    pts = [tuple(base)]
    for i in large:
        q = list(base); q[i] += 1; pts.append(tuple(q))
    samples = []
    for q in pts:
        v, k = value_cost(shape, q)
        samples.append((q, v, k, k - M_(v)))
    q0, v0, k0, l0 = samples[0]
    for (tsh, te0, tk0, tv0) in LOOK.get(odd(v0), []):
        if tk0 - M_(tv0) > l0:
            continue
        # match the other samples with the same target shape: collect ALL candidates per sample
        opts, ok = [], True
        for (q, v, k, lv) in samples[1:]:
            cands = []
            for (sh2, te, tk, tv) in LOOK.get(odd(v), []):
                if sh2 == tsh and tk - M_(tv) <= lv:
                    diff = tuple(a - b for a, b in zip(te, te0))
                    if all(x in (0, 1) for x in diff):
                        cands.append((diff, (tv.bit_length() - v.bit_length()) - (tv0.bit_length() - v0.bit_length())))
            if not cands:
                ok = False; break
            opts.append(cands)
        if not ok:
            continue
        for combo in itertools.product(*opts):
            Bcols = [c[0] for c in combo]; dcol = [c[1] for c in combo]
            res = verify(shape, pat, T, tsh, te0, tk0, tv0, v0, k0, Bcols, dcol, large, base, p)
            if res:
                return tsh
    return None


def verify(shape, pat, T, tsh, te0, tk0, tv0, v0, k0, Bcols, dcol, large, base, p):
    if True:
        # symbolic verification
        zs = sp.symbols(f"z0:{p}", positive=True)
        Psrc = [sp.Integer(2) ** c if c is not None else zs[i] for i, c in enumerate(pat)]
        # target exponent j = te0[j] + sum_i Bcols[i][j] * (x_large_i - base_i)
        Ptgt = []
        for j in range(len(te0)):
            expr = sp.Integer(2) ** te0[j]
            for col, i in zip(Bcols, large):
                if col[j]:
                    expr = expr * zs[i] / sp.Integer(2) ** base[i]
            Ptgt.append(expr)
        d0 = (tv0.bit_length() - v0.bit_length())
        shift = sp.Integer(2) ** d0
        for dc, i in zip(dcol, large):
            shift = shift * (zs[i] / sp.Integer(2) ** base[i]) ** dc
        src = sp.sympify(re.sub("P", lambda m, it=iter(range(p)): f"X{next(it)}", shape),
                         locals={f"X{i}": Psrc[i] for i in range(p)})
        tgt = sp.sympify(re.sub("P", lambda m, it=iter(range(len(te0))): f"X{next(it)}", tsh),
                         locals={f"X{j}": Ptgt[j] for j in range(len(te0))})
        if sp.expand(tgt - shift * src) != 0:
            return False
        # exponents >= 1 on region (min at corner x = T for nonnegative slopes)
        corner_ok = all(te0[j] + sum(col[j] * (T - base[i]) for col, i in zip(Bcols, large)) >= 1
                        for j in range(len(te0)))
        # level_t - level_s = (k_t - k_s) - delta, affine in x_large
        slope = [sum(col) - 1 - dc for col, dc in zip(Bcols, dcol)]   # d(k_t)/dx - d(k_s)/dx - d(delta)/dx
        val_corner = (tk0 - k0 - d0) + sum(s * (T - base[i]) for s, i in zip(slope, large))
        return corner_ok and all(s <= 0 for s in slope) and val_corner <= 0


TY = 9
closed = unclosed = 0
pts_ok = pts_bad = 0
pex = []
uex = []
for S, T in list(L3.items()) + list(L2.items()):
    for (_, pat) in regions(S, T):
        if status(S, pat, max(T, 1)) != "valid":
            continue
        for y in list(range(1, TY)) + [None]:
            shape = "(2+P)*(" + S + ")"
            full = (y,) + pat
            TT = max(T, TY)
            if status(shape, full, TT) != "valid" or canon(shape) in LISTED:
                continue
            if all(x is not None for x in full):
                v, k = value_cost(shape, full)
                lv = k - M_(v)
                if any(kk - M_(tv) <= lv for (_, _, kk, tv) in LOOK.get(odd(v), [])):
                    pts_ok += 1
                else:
                    pts_bad += 1
                    if len(pex) < 5:
                        pex.append((shape, full, v))
                continue
            if try_close(shape, full, TT):
                closed += 1
            else:
                unclosed += 1
                if len(uex) < 8:
                    uex.append((canon(shape), full))
print(f"symbolic regions closed: {closed}; unclosed: {unclosed}")
print(f"finite points closed: {pts_ok}; not found in lookup: {pts_bad}", pex)
for u in uex:
    print("  unclosed:", u)
