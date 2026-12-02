"""Full (computer-assisted, exact) induction-step check for AX-IC-0010.

Claim checked: for every combination of listed-shape regions that an optimal-expression
induction can produce, if the combined region has level <= 3 then it equals a listed shape
instance of level <= the combined level (symbolically for unbounded exponents, exactly for
finite points).

Regions: (shape, pattern), pattern entries = fixed exponent or None (">= T"); thresholds are
per variable.  Region validity / level range is decided by the r-polynomial method
(level3_patterns_rigorous.py): v = 2^(sum e) r(u), r a polynomial with nonnegative
coefficients (all shapes are multilinear in the P's), level = lit + 1 - ceil(log2 r),
r in (C, r_max] on the region.

Cases (see proofs/informal/level3_plan.md):
  PRODUCTS  all pairs of valid regions with lmin_a + lmin_b <= 4  (level(ab) >= la + lb - 1);
  SUMS      2^j a + y, a any valid region, j = 0 or a P-variable, y in {2,...,14} (sum_yN),
            y written with exactly ||y||_2 twos.
Unbounded regions whose status is mixed are refined by raising T (up to TMAX).

Usage: python experiments/python/level3_closure_full.py [E2=18] [TMAX=12]
"""
import itertools
import re
import sys
from collections import defaultdict
from fractions import Fraction

import sympy as sp

E2 = int(sys.argv[1]) if len(sys.argv) > 1 else 18
TMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12

L3T = {"(2+P)*(2+P*(2+P)*(2+P))": 6, "(2+P)*(2+P)*(2+P*(2+P))": 7, "(2+P)*(2+P*(2+P*(2+P)))": 5,
       "2+P*(2+P)*(2+P*(2+P))": 4, "(2+P*(2+P))*(2+P*(2+P))": 5, "((2+P)*(2+P)+2)*(2+P)": 6,
       "(2+P)*(2+P*(2+P))+2": 4, "2+P*(2+P)*(2+P)*(2+P)": 5, "(2+P)*(2+P)*(2+P)*(2+P)": 9,
       "(2+P)*(2+P)*(2+P)+2": 5, "2+P*(2+P*(2+P))": 1, "(2+P)*(2+P*(2+P))": 1,
       "2+P*(2+P)*(2+P)": 1, "(2+P)*(2+P)*(2+P)": 1, "(2+P)*(2+P)+2": 1}
L2T = {"2+P*(2+P)": 1, "(2+P)*(2+P)": 1}
L1T = {"P": 1, "2+P": 1}
ALLT = {**L1T, **L2T, **L3T}
LISTED = set(ALLT)
YEXPR = {2: "2", 4: "2*2", 6: "2+2+2", 8: "2*2*2", 10: "2+2*2*2", 12: "2*(2+2+2)", 14: "2+2*(2+2+2)"}

M_ = lambda v: (v - 1).bit_length() - 1  # noqa: E731
odd = lambda v: v >> ((v & -v).bit_length() - 1)  # noqa: E731


def floor_log2(q):
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** k > q:
        k -= 1
    while Fraction(2) ** (k + 1) <= q:
        k += 1
    return k


def ceil_log2(q):
    k = floor_log2(q)
    return k if Fraction(2) ** k == q else k + 1


_rp = {}


def r_poly(shape):
    if shape not in _rp:
        p = shape.count("P")
        us = sp.symbols(f"u0:{p}", positive=True)
        it = iter(range(p))
        expr = re.sub("P", lambda m: f"(1/u{next(it)})", shape)
        r = sp.expand(sp.cancel(sp.sympify(expr, locals={f"u{i}": us[i] for i in range(p)}) * sp.Mul(*us)))
        poly = sp.Poly(r, *us) if p else None
        assert p == 0 or all(c >= 0 for c in poly.coeffs()), shape
        _rp[shape] = (sp.lambdify(us, r, modules=[{"Rational": Fraction}]) if False else r, us,
                      len(re.findall(r"2", shape)))
    return _rp[shape]


def level_range(shape, pat, Ts):
    """(lmin, lmax) of level on the region; lmax = None means an unattained supremum is used."""
    r, us, lit = r_poly(shape)
    if not us:
        v = int(sp.sympify(shape))
        return (None, None)
    smax = {us[i]: sp.Rational(1, 2 ** (Ts[i] if c is None else c)) for i, c in enumerate(pat)}
    rmax = Fraction(str(r.subs(smax)))
    lmin = lit + 1 - ceil_log2(rmax)
    if all(c is not None for c in pat):
        return (lmin, lmin)
    sinf = {us[i]: (0 if c is None else sp.Rational(1, 2 ** c)) for i, c in enumerate(pat)}
    C = Fraction(str(r.subs(sinf)))
    lmax = lit + 1 - (floor_log2(C) + 1)
    return (lmin, lmax)


def compile_shape(sh):
    p = sh.count("P")
    it = iter(range(p))
    t = re.sub("P", lambda m: f"(2**e[{next(it)}])", sh)
    return compile(t, "<s>", "eval"), p, len(re.findall(r"2", sh))


_cs = {}


def value_cost(sh, e):
    if sh not in _cs:
        _cs[sh] = compile_shape(sh)
    code, p, lit = _cs[sh]
    return eval(code), lit + sum(e)


# ---- lookup of listed instances (for candidate generation and finite points) ----
LOOK = defaultdict(list)
for sh in sorted(LISTED):
    code, p, lit = compile_shape(sh)
    rng = range(1, E2 + 1)
    for e in itertools.product(rng, repeat=p):
        v = eval(code)
        k = lit + sum(e)
        if k - M_(v) <= 3:
            LOOK[odd(v)].append((sh, e, k, v))
print("lookup odd parts:", len(LOOK), flush=True)


def verify(shape, pat, Ts, tsh, te0, tk0, tv0, v0, k0, Bcols, dcol, large, base):
    p = len(pat)
    zs = sp.symbols(f"z0:{p}", positive=True)
    Psrc = [sp.Integer(2) ** c if c is not None else zs[i] for i, c in enumerate(pat)]
    Ptgt = []
    for j in range(len(te0)):
        expr = sp.Integer(2) ** te0[j]
        for col, i in zip(Bcols, large):
            if col[j]:
                expr = expr * zs[i] / sp.Integer(2) ** base[i]
        Ptgt.append(expr)
    d0 = tv0.bit_length() - v0.bit_length()
    shift = sp.Integer(2) ** d0
    for dc, i in zip(dcol, large):
        shift = shift * (zs[i] / sp.Integer(2) ** base[i]) ** dc
    it1 = iter(range(p))
    src = sp.sympify(re.sub("P", lambda m: f"X{next(it1)}", shape), locals={f"X{i}": Psrc[i] for i in range(p)})
    it2 = iter(range(len(te0)))
    tgt = sp.sympify(re.sub("P", lambda m: f"X{next(it2)}", tsh), locals={f"X{j}": Ptgt[j] for j in range(len(te0))})
    if sp.expand(tgt - shift * src) != 0:
        return False
    corner_ok = all(te0[j] + sum(col[j] * (Ts[i] - base[i]) for col, i in zip(Bcols, large)) >= 1
                    for j in range(len(te0)))
    slope = [sum(col) - 1 - dc for col, dc in zip(Bcols, dcol)]
    val_corner = (tk0 - k0 - d0) + sum(s * (Ts[i] - base[i]) for s, i in zip(slope, large))
    delta_corner = d0 + sum(dc * (Ts[i] - base[i]) for dc, i in zip(dcol, large))
    delta_ok = all(dc <= 0 for dc in dcol) and delta_corner <= 0   # target <= source on region
    return corner_ok and delta_ok and all(s <= 0 for s in slope) and val_corner <= 0


LOOK2 = None


def build_look2():
    """Larger lookup, built on demand: exponents <= 32 for <= 3-parameter shapes, <= 24 for 4."""
    L = defaultdict(list)
    for sh in sorted(LISTED):
        code, p, lit = compile_shape(sh)
        rng = range(1, (32 if p <= 3 else 24) + 1)
        for e in itertools.product(rng, repeat=p):
            v = eval(code)
            k = lit + sum(e)
            if k - M_(v) <= 3:
                L[odd(v)].append((sh, e, k, v))
    print("extended lookup odd parts:", len(L), flush=True)
    return L


def try_close(shape, pat, Ts, look=None):
    look = LOOK if look is None else look
    large = [i for i, c in enumerate(pat) if c is None]
    base = [c if c is not None else Ts[i] + 2 for i, c in enumerate(pat)]
    pts = [tuple(base)]
    for i in large:
        q = list(base); q[i] += 1; pts.append(tuple(q))
    samples = []
    for q in pts:
        v, k = value_cost(shape, q)
        samples.append((v, k, k - M_(v)))
    v0, k0, l0 = samples[0]
    for (tsh, te0, tk0, tv0) in look.get(odd(v0), []):
        if tk0 - M_(tv0) > l0:
            continue
        opts = []
        for (v, k, lv) in samples[1:]:
            c = []
            for (sh2, te, tk, tv) in look.get(odd(v), []):
                if sh2 == tsh and tk - M_(tv) <= lv:
                    diff = tuple(a - b for a, b in zip(te, te0))
                    if all(x in (0, 1) for x in diff):
                        c.append((diff, (tv.bit_length() - v.bit_length()) - (tv0.bit_length() - v0.bit_length())))
            if not c:
                break
            opts.append(c)
        else:
            for combo in itertools.product(*opts):
                if verify(shape, pat, Ts, tsh, te0, tk0, tv0, v0, k0,
                          [x[0] for x in combo], [x[1] for x in combo], large, base):
                    return True
    return False


def point_ok(shape, pat):
    v, k = value_cost(shape, pat)
    lv = k - M_(v)
    if lv > 3:
        return True                       # not a level <= 3 combination: nothing to show
    look = LOOK if LOOK2 is None else LOOK2
    return any(kk - M_(tv) <= lv and tv <= v for (_, _, kk, tv) in look.get(odd(v), []))


stats = defaultdict(int)
bad = []


def handle(shape, pat, Ts, depth=0):
    """Close one combined region (refining mixed regions)."""
    if all(c is not None for c in pat):
        stats["points"] += 1
        if not point_ok(shape, pat):
            stats["points_FAIL"] += 1
            bad.append(("point", shape, pat))
        return
    lmin, lmax = level_range(shape, pat, Ts)
    if lmin > 3:
        stats["invalid"] += 1
        return
    if lmax <= 3:
        stats["symbolic"] += 1
        if not try_close(shape, pat, Ts):
            global LOOK2
            if LOOK2 is None:
                LOOK2 = build_look2()
            if try_close(shape, pat, Ts, LOOK2):
                stats["symbolic_closed_extended"] += 1
                return
            for i, c in enumerate(pat):
                if c is None and Ts[i] < TMAX:
                    stats["symbolic_refined"] += 1
                    q = list(pat); q[i] = Ts[i]
                    handle(shape, tuple(q), Ts, depth + 1)
                    T2 = list(Ts); T2[i] = Ts[i] + 1
                    handle(shape, pat, tuple(T2), depth + 1)
                    return
            stats["symbolic_FAIL"] += 1
            bad.append(("symbolic", shape, pat, Ts))
        return
    # mixed: refine the first unbounded variable whose threshold can still grow
    for i, c in enumerate(pat):
        if c is None and Ts[i] < TMAX:
            for val in [Ts[i]]:
                q = list(pat); q[i] = val
                handle(shape, tuple(q), Ts, depth + 1)
            T2 = list(Ts); T2[i] = Ts[i] + 1
            handle(shape, pat, tuple(T2), depth + 1)
            return
    stats["mixed_UNRESOLVED"] += 1
    bad.append(("mixed", shape, pat, Ts))


def valid_regions():
    out = []
    for sh, T in ALLT.items():
        p = sh.count("P")
        choices = list(range(1, T)) + [None]
        for pat in itertools.product(choices, repeat=p):
            Ts = tuple([T] * p)
            lmin, lmax = level_range(sh, pat, Ts)
            if lmin <= 3:
                out.append((sh, pat, Ts, lmin))
    return out


R = valid_regions()
print("valid listed regions:", len(R), flush=True)

# PRODUCTS
for a in range(len(R)):
    sa, pa, Ta, la = R[a]
    for b in range(a, len(R)):
        sb, pb, Tb, lb = R[b]
        if la + lb > 4:
            continue
        shape = "(" + sa + ")*(" + sb + ")"
        if sa == "P" or sb == "P":
            stats["power_of_2_scaling"] += 1           # 2^e * x: same odd part, level invariant
            continue
        handle(shape, pa + pb, Ta + Tb)
print("products done:", dict(stats), flush=True)

# SUMS
for (sa, pa, Ta, la) in R:
    for y, yex in YEXPR.items():
        handle("(" + sa + ")+" + yex, pa, Ta)                       # j = 0
        for j in list(range(1, 10)):
            handle("P*(" + sa + ")+" + yex, (j,) + pa, (10,) + Ta)
        handle("P*(" + sa + ")+" + yex, (None,) + pa, (10,) + Ta)   # j >= 10
print("ALL done:", dict(stats))
import pickle
pickle.dump(bad, open("level3_closure_full_failures.pkl", "wb"))
for x in bad[:15]:
    print("  FAIL:", x)
print("failures saved:", len(bad))
