"""Induction-step (closure) check for the level <= LMAX shape classification, LMAX = 4.

Same proof structure as level3_closure_full.py / proofs/informal/level3_classification.md:
  PRODUCTS  pairs of valid regions with lmin_a + lmin_b <= LMAX + 1,
  SUMS      2^j a + y, j = 0 or a P-variable, y even < 2^(LMAX+1), y at its exact cost.
Deciding steps use the sympy-free exact core (level_range2, verify2).  Valid regions come
from adaptive refinement (regions_adaptive.refine); mixed or unclosed combined regions are
refined adaptively up to TCAP.  Candidate targets come from inverse shape evaluation
(shape_parser.solve) applied to v >> j, so target value <= source value is built in.

Usage: python experiments/python/level4_closure.py [LMAX=4] [LIMIT_PRODUCTS] [LIMIT_SUMS]
"""
import itertools
import re
import sys
import time
from collections import defaultdict

sys.path.insert(0, "experiments/python")
exec(open("experiments/python/regions_adaptive.py").read().split('if __name__ == "__main__":')[0])
from shape_parser import solve, tree  # noqa: E402

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4
LIM_P = int(sys.argv[2]) if len(sys.argv) > 2 else None
LIM_S = int(sys.argv[3]) if len(sys.argv) > 3 else None
TCAP_C = 64
YC = {2: (1, '2'), 4: (2, '2*2'), 6: (3, '2+2*2'), 8: (3, '2*2*2'), 10: (4, '2+2*2*2'),
      12: (4, '2*(2+2*2)'), 14: (5, '2+2*(2+2*2)'), 16: (4, '2*2*2*2'), 18: (5, '2+2*2*2*2'),
      20: (5, '2*(2+2*2*2)'), 22: (6, '2+2*(2+2*2*2)'), 24: (5, '2*2*(2+2*2)'),
      26: (6, '2+2*2*(2+2*2)'), 28: (6, '2*(2+2*(2+2*2))'), 30: (7, '2+2*(2+2*(2+2*2))')}
YS = {y: c for y, c in YC.items() if y < 2 ** (LMAX + 1)}
for y, (c, e) in YS.items():                      # sanity: expression value and cost
    assert eval(e) == y and e.count("2") == c

L4 = [l.split()[-1] for l in open("results/2026-12-02-level4-shapes.txt") if l.startswith("  n=")]
L3 = ["(2+P)*(2+P*(2+P)*(2+P))", "(2+P)*(2+P)*(2+P*(2+P))", "(2+P)*(2+P*(2+P*(2+P)))",
      "2+P*(2+P)*(2+P*(2+P))", "(2+P*(2+P))*(2+P*(2+P))", "((2+P)*(2+P)+2)*(2+P)",
      "(2+P)*(2+P*(2+P))+2", "2+P*(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)*(2+P)",
      "(2+P)*(2+P)*(2+P)+2", "2+P*(2+P*(2+P))", "(2+P)*(2+P*(2+P))", "2+P*(2+P)*(2+P)",
      "(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)+2"]
LOW = ["P", "2+P", "2+P*(2+P)", "(2+P)*(2+P)"]
SHAPES = list(dict.fromkeys(LOW + L3 + (L4 if LMAX >= 4 else [])))
TREES = {s: tree(s) for s in SHAPES}
LITS = {s: len(re.findall(r"2", s)) for s in SHAPES}
M_ = lambda v: (v - 1).bit_length() - 1  # noqa: E731


def ev(shape, e):
    it = iter(range(len(e)))
    return eval(re.sub("P", lambda m: f"(2**{e[next(it)]})", shape))


def candidates(v, lv):
    """Listed instances w with w = v >> j (j >= 0) and level(w) <= lv: (shape, e, cost, w)."""
    out = []
    a = (v & -v).bit_length() - 1
    for j in range(0, a):
        w = v >> j
        for s in SHAPES:
            for sol in solve(TREES[s], w):
                e = tuple(sol[i] for i in range(len(sol)))
                k = LITS[s] + sum(e)
                if k - M_(w) <= lv:
                    out.append((s, e, k, w))
    return out


_cand_cache = {}


def cands_cached(v, lv):
    key = (v, lv)
    if key not in _cand_cache:
        if len(_cand_cache) > 200000:
            _cand_cache.clear()
        _cand_cache[key] = candidates(v, lv)
    return _cand_cache[key]


def try_close(shape, pat, Ts):
    large = [i for i, c in enumerate(pat) if c is None]
    base = [c if c is not None else Ts[i] + 2 for i, c in enumerate(pat)]
    pts = [tuple(base)]
    for i in large:
        q = list(base); q[i] += 1; pts.append(tuple(q))
    samples = []
    for q in pts:
        v = ev(shape, q)
        k = len(re.findall(r"2", shape)) + sum(q)
        samples.append((v, k, k - M_(v)))
    v0, k0, l0 = samples[0]
    for (tsh, te0, tk0, tv0) in cands_cached(v0, l0):
        opts = []
        for (v, k, lv) in samples[1:]:
            c = []
            for (sh2, te, tk, tv) in cands_cached(v, lv):
                if sh2 == tsh:
                    diff = tuple(x - y for x, y in zip(te, te0))
                    if all(x in (0, 1) for x in diff):
                        c.append((diff, (tv.bit_length() - v.bit_length()) - (tv0.bit_length() - v0.bit_length())))
            if not c:
                break
            opts.append(c)
        else:
            for combo in itertools.product(*opts):
                if verify2(shape, pat, Ts, tsh, te0, tk0, tv0, v0, k0,
                           [x[0] for x in combo], [x[1] for x in combo], large, base):
                    return True
    return False


def point_ok(shape, pat):
    v = ev(shape, pat)
    k = len(re.findall(r"2", shape)) + sum(pat)
    lv = k - M_(v)
    if lv > LMAX:
        return True
    return bool(cands_cached(v, lv))


stats = defaultdict(int)
bad = []


def handle(shape, pat, Ts):
    stack = [(pat, Ts)]
    while stack:
        pat, Ts = stack.pop()
        if all(c is not None for c in pat):
            stats["points"] += 1
            if not point_ok(shape, pat):
                stats["points_FAIL"] += 1
                bad.append(("point", shape, pat))
            continue
        lmin, lmax = level_range2(shape, pat, Ts)
        if lmin > LMAX:
            stats["invalid"] += 1
            continue
        # Sound for mixed regions too: verify2 checks target = 2^delta * source and
        # level(target) <= level(source) on the WHOLE region, so wherever the source has
        # level <= LMAX the target is a valid listed instance (and elsewhere nothing is needed).
        if try_close(shape, pat, Ts):
            stats["symbolic" if lmax <= LMAX else "symbolic_mixed"] += 1
            continue
        cand = [i for i, c in enumerate(pat) if c is None]
        i = min(cand, key=lambda j: Ts[j])
        if Ts[i] >= TCAP_C:
            stats["FAIL"] += 1
            bad.append(("region", shape, pat, Ts, (lmin, lmax)))
            continue
        stats["refined"] += 1
        q = list(pat); q[i] = Ts[i]
        stack.append((tuple(q), Ts))
        T2 = list(Ts); T2[i] += 1
        stack.append((pat, tuple(T2)))


t0 = time.time()
R = []
for s in SHAPES:
    valid, unres, _ = refine(s, LMAX)
    assert not unres, s
    for pat, Ts in valid:
        lmin, _ = level_range2(s, pat, Ts)
        R.append((s, pat, Ts, lmin))
print(f"valid regions (level <= {LMAX}): {len(R)}  [{time.time() - t0:.0f}s]", flush=True)

# Operand reduction (sound): the induction hypothesis only needs SOME representation of each
# operand as an upward-scaled instance at no greater cost.  A point region whose value is an
# upward-scaled instance (level <=) of an instance lying in a NON-point valid region is dropped.
FREE = defaultdict(list)
for (s, pat, Ts, lmin) in R:
    if any(c is None for c in pat):
        FREE[s].append((pat, Ts))


def in_free_region(s, e):
    for pat, Ts in FREE.get(s, []):
        if all((c == x) if c is not None else (x >= T) for c, x, T in zip(pat, e, Ts)):
            return True
    return False


R_op = []
dropped = 0
for (s, pat, Ts, lmin) in R:
    if all(c is not None for c in pat):
        v = ev(s, pat)
        k = LITS[s] + sum(pat)
        lv = k - M_(v)
        if any(in_free_region(s2, e2) for (s2, e2, k2, w2) in cands_cached(v, lv)):
            dropped += 1
            continue
    R_op.append((s, pat, Ts, lmin))
print(f"operand regions after reduction: {len(R_op)} (dropped {dropped} covered points)", flush=True)
R = R_op

pairs = 0
for a in range(len(R)):
    sa, pa, Ta, la = R[a]
    if sa == "P":
        continue
    for b in range(a, len(R)):
        sb, pb, Tb, lb = R[b]
        if sb == "P" or la + lb > LMAX + 1:
            continue
        pairs += 1
        if LIM_P is not None and pairs > LIM_P:
            break
        handle("(" + sa + ")*(" + sb + ")", pa + pb, Ta + Tb)
    if LIM_P is not None and pairs > LIM_P:
        break
print(f"products ({pairs} region pairs): {dict(stats)}  [{time.time() - t0:.0f}s]", flush=True)

ns = 0
for (sa, pa, Ta, la) in R:
    for y, (cy, ye) in YS.items():
        ns += 1
        if LIM_S is not None and ns > LIM_S:
            break
        handle("(" + sa + ")+" + ye, pa, Ta)
        handle("P*(" + sa + ")+" + ye, (None,) + pa, (1,) + Ta)
    if LIM_S is not None and ns > LIM_S:
        break
print(f"ALL ({ns} sum cases): {dict(stats)}  [{time.time() - t0:.0f}s]")
for x in bad[:20]:
    print("  FAIL:", x)
import pickle  # noqa: E402
pickle.dump(bad, open(f"level{LMAX}_closure_failures.pkl", "wb"))
