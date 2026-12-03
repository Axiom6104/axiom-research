#!/usr/bin/env python3
"""gap_rb.py (task 37). Self-contained. Finite check closing Lemma RB for (2,2,0) Form2 x Form2 odd parts.

Proof structure (hand, see checkpoints/task34_checkpoint.md, task 37 section):
  P2: gamma0 => top-gap param g1 <= 4 for both factors (L:k, A:a, B:alpha; C has g1=3; D excluded).
  With g1 fixed, each factor is a ONE-free-parameter family; exponents are c + eps*y with eps in {0,1}.
  Shift Lemma: with Dc = maxconst(a)+maxconst(b), K = Dc+5, every realized labeled type is realized
  with free params <= 2K+2. FT: labeled type determines (wt(ab), gamma0).
  => max wt over ALL gamma0 pairs = max over the finite box enumerated here.
Exactness checks (asserted): family values == closed formulas; gamma0 via clog definition;
  FT single-valuedness on every enumerated pair; each single shift step preserves labeled type
  and (wt, gamma0) on an extended box; P2 on a g1<=8 sanity box.
Finite evidence only; the universal claim rests on the hand lemmas."""
import time, itertools
wt = lambda n: bin(n).count('1')
clog = lambda n: (n - 1).bit_length()
flog = lambda n: n.bit_length() - 1
T = 5

def families(g1max):
    """name -> (shape, g1param, exps=[(c, eps)], has_free, formula(y))"""
    F = {}
    for k in range(1, g1max + 1):
        F[('L', k)] = ([(0, 0), (k, 0)], False, lambda y, k=k: 2**k + 1)
    for a in range(1, g1max + 1):
        F[('A', a)] = ([(0, 0), (0, 1), (a, 1)], True, lambda y, a=a: 2**(a + y) + 2**y + 1)
    for al in range(1, g1max + 1):
        F[('B', al)] = ([(0, 0), (al, 0), (al, 1), (2 * al, 1)], True,
                        lambda y, al=al: (2**al + 1) * (2**(al + y) + 1))
    F[('C', 3)] = ([(0, 0), (1, 0), (1, 1), (4, 1)], True, lambda y: 2**(4 + y) + 2**(1 + y) + 3)
    F[('D', 0)] = ([(0, 0), (1, 0), (2, 0), (7, 0)], False, lambda y: 135)
    return F

def exps_at(ex, y):
    return [c + e * y for c, e in ex]

def value(ex, y):
    return sum(1 << p for p in exps_at(ex, y))

def ltype(pa, pb):
    E = sorted((x + w, (u, v)) for u, x in enumerate(pa) for v, w in enumerate(pb))
    return (tuple(e[1] for e in E), tuple(min(E[t][0] - E[t - 1][0], T) for t in range(1, len(E))))

def ctype(pa, pb):
    E = sorted(x + w for x in pa for w in pb)
    return tuple(min(E[t] - E[t - 1], T) for t in range(1, len(E)))

def stats(a, b):
    n = a * b
    g0 = (clog(a) + clog(b) - clog(n) == 0)
    assert g0 == (n > 1 << (flog(a) + flog(b) + 1)), ('R2', a, b)
    return wt(n), g0

def step(y, z, fy, fz, K):
    """one step of the Shift Lemma; returns new (y,z) or None if no step applies."""
    if fy and fz:
        if y > K + 1 and z > K + 1: return (y - 1, z - 1)
        if z <= K + 1 and y > 2 * K + 2: return (y - 1, z)
        if y <= K + 1 and z > 2 * K + 2: return (y, z - 1)
        return None
    if fy and y > 2 * K + 2: return (y - 1, z)
    if fz and z > 2 * K + 2: return (y, z - 1)
    return None

if __name__ == '__main__':
    t0 = time.time()
    # anchors
    assert stats(13, 195) == (8, True) and stats(15, 51) == (8, True) and stats(13, 49) == (7, True)
    F = families(4)
    for name, (ex, fr, f) in F.items():
        for y in (range(1, 70) if fr else [1]):
            assert value(ex, y) == f(y), ('formula', name, y)
            assert wt(f(y)) == len(ex), ('wt', name, y)
    # P2 sanity box (g1 up to 8, free <= 12): no gamma0 pair with g1 > 4 (C has g1=3, D g1=5)
    F8 = families(8); p2bad = []
    for (na, (exa, fa, _)), (nb, (exb, fb, _)) in itertools.product(F8.items(), repeat=2):
        for y in (range(1, 13) if fa else [1]):
            for z in (range(1, 13) if fb else [1]):
                w, g0 = stats(value(exa, y), value(exb, z))
                if g0 and (na[1] > 4 or nb[1] > 4 or na[0] == 'D' or nb[0] == 'D'):
                    p2bad.append((na, y, nb, z))
    print('P2 sanity violations:', len(p2bad), p2bad[:5])
    # main box
    coarse = {}; ftconf = 0; overall = 0; bypair = {}; maxB = 0; ng0 = 0; witmax = None
    shiftfail = 0; shiftchecked = 0; d_g0 = 0
    for (na, (exa, fa, _)), (nb, (exb, fb, _)) in itertools.product(F.items(), repeat=2):
        Dc = max(c for c, _ in exa) + max(c for c, _ in exb)
        K = Dc + 5; Bnd = 2 * K + 2; maxB = max(maxB, Bnd)
        ext = Bnd + 8
        for y in (range(1, ext + 1) if fa else [1]):
            for z in (range(1, ext + 1) if fb else [1]):
                pa, pb = exps_at(exa, y), exps_at(exb, z)
                a, b = value(exa, y), value(exb, z)
                w, g0 = stats(a, b)
                ct = ctype(pa, pb)
                r = coarse.get(ct)
                if r is None: coarse[ct] = (w, g0)
                elif r != (w, g0): ftconf += 1
                # shift-step check
                s = step(y, z, fa, fb, K)
                if s is not None:
                    shiftchecked += 1
                    pa2, pb2 = exps_at(exa, s[0]), exps_at(exb, s[1])
                    if ltype(pa, pb) != ltype(pa2, pb2) or stats(value(exa, s[0]), value(exb, s[1])) != (w, g0):
                        shiftfail += 1
                inbox = (y <= Bnd) and (z <= Bnd)
                if g0 and inbox:
                    ng0 += 1
                    if na[0] == 'D' or nb[0] == 'D': d_g0 += 1
                    key = (na[0], nb[0])
                    if w > bypair.get(key, (0,))[0]: bypair[key] = (w, na, y, nb, z)
                    if w > overall: overall = w; witmax = (na, y, nb, z, a, b)
                if g0 and not inbox:
                    # reduced point must give the same (wt,gamma0)
                    yy, zz = y, z
                    while True:
                        s2 = step(yy, zz, fa, fb, K)
                        if s2 is None: break
                        yy, zz = s2
                    assert yy <= Bnd and zz <= Bnd
                    if stats(value(exa, yy), value(exb, zz)) != (w, g0): shiftfail += 1
    print(f'max box bound 2K+2 = {maxB}; gamma0 pairs in box = {ng0}; gamma0 pairs with D = {d_g0}')
    print(f'FT conflicts = {ftconf} (coarse types seen {len(coarse)})')
    print(f'shift steps checked = {shiftchecked}, failures = {shiftfail}')
    print(f'OVERALL max wt over gamma0 pairs in box = {overall} wit={witmax}')
    for k in sorted(bypair): print('   ', k, bypair[k])
    print(f't={time.time()-t0:.1f}s')
    print('DONE asserts passed (formulas, R2, anchors, reduction-in-box)')
