#!/usr/bin/env python3
"""gap_type3.py (task 36). Self-contained. Tests Lemma FT and type saturation (evidence for Lemma RB)
for (2,2,0) Form2 x Form2 odd parts. Finite evidence only.
FT: with T=5, the sorted exponent multiset {p_i+q_j} with consecutive gaps capped at T (coarse type)
determines (wt(ab), gamma0). Conflicts are COUNTED (a conflict would refute FT or reveal a bug).
Saturation: per G, number of coarse/labeled types, and how many types are new vs the previous G.
minsize(type) = min over realizations of the max gap parameter; we report the max over types."""
import time
wt = lambda n: bin(n).count('1')
clog = lambda n: (n - 1).bit_length()
flog = lambda n: n.bit_length() - 1
T = 5

def g1(n):
    k = flog(n); r = n - (1 << k)
    return k - flog(r) if r else None

def odd_parts(G):
    F = {}
    def add(sh, p, v):
        if v > 1 and v not in F: F[v] = (sh, p)
    for k in range(1, G + 1): add('L', (k,), 2**k + 1)
    for a in range(1, G + 1):
        for b in range(1, G + 1): add('A', (a, b), 2**(a + b) + 2**b + 1)
    for al in range(1, G + 1):
        for d in range(1, G + 1): add('B', (al, d), (2**al + 1) * (2**(al + d) + 1))
    for g in range(1, G + 1): add('C', (g,), 2**(4 + g) + 2**(1 + g) + 3)
    add('D', (0,), 135)
    return F

def bits(n): return [i for i in range(n.bit_length()) if n >> i & 1]

def run(G):
    F = odd_parts(G); V = sorted(F)
    B = {v: bits(v) for v in V}
    coarse = {}; labeled = {}; conf = []; npairs = 0
    for i in range(len(V)):
        a = V[i]; pa = B[a]; sa, para = F[a]; ka = flog(a)
        for j in range(i, len(V)):
            b = V[j]; pb = B[b]; sb, parb = F[b]; kb = flog(b)
            n = a * b
            w = wt(n); g0 = (n > 1 << (ka + kb + 1))
            assert g0 == (clog(a) + clog(b) - clog(n) == 0), ('R2', a, b)
            size = max(para + parb)
            E = sorted((x + y, (u, v)) for u, x in enumerate(pa) for v, y in enumerate(pb))
            gaps = tuple(min(E[t][0] - E[t - 1][0], T) for t in range(1, len(E)))
            ct = gaps
            lt = (sa, sb, tuple(e[1] for e in E), gaps)
            r = coarse.get(ct)
            if r is None: coarse[ct] = [w, g0, size, (a, b)]
            else:
                if (r[0], r[1]) != (w, g0) and len(conf) < 10: conf.append((ct, r, (w, g0, a, b)))
                if (r[0], r[1]) != (w, g0): npairs += 1
                if size < r[2]: r[2] = size; r[3] = (a, b)
            r = labeled.get(lt)
            if r is None: labeled[lt] = [w, g0, size, (a, b)]
            elif size < r[2]: r[2] = size; r[3] = (a, b)
    return F, coarse, labeled, conf, npairs

if __name__ == '__main__':
    t0 = time.time(); budget = 900.0
    prevc = prevl = None
    for G in (12, 18, 24, 30):
        if time.time() - t0 > budget: print('GUARD time before G=', G); break
        F, coarse, labeled, conf, nconf = run(G)
        g0c = {k: v for k, v in coarse.items() if v[1]}
        g0l = {k: v for k, v in labeled.items() if v[1]}
        print(f'G={G} nodd={len(F)} coarse={len(coarse)} labeled={len(labeled)} '
              f'gamma0: coarse={len(g0c)} labeled={len(g0l)}')
        print(f'   FT conflicts={nconf} sample={conf[:3]}')
        print(f'   gamma0 max wt over types={max(v[0] for v in g0c.values())}')
        mc = max(g0c.values(), key=lambda v: v[2]); ml = max(g0l.values(), key=lambda v: v[2])
        print(f'   max minsize gamma0 coarse={mc[2]} wit={mc[3]}  labeled={ml[2]} wit={ml[3]}')
        mca = max(coarse.values(), key=lambda v: v[2]); mla = max(labeled.values(), key=lambda v: v[2])
        print(f'   max minsize all coarse={mca[2]} labeled={mla[2]}')
        if prevc is not None:
            nc = [k for k in g0c if k not in prevc]; nl = [k for k in g0l if k not in prevl]
            print(f'   NEW gamma0 types vs prev G: coarse={len(nc)} labeled={len(nl)}'
                  f' sample_l={[(k[0], k[1], g0l[k]) for k in nl[:4]]}')
        bypair = {}
        for k, v in g0l.items():
            key = (k[0], k[1]); bypair[key] = max(bypair.get(key, 0), v[0])
        print('   gamma0 max wt by ordered shape pair:', dict(sorted(bypair.items())))
        prevc, prevl = g0c, g0l
        print(f'   t={time.time()-t0:.1f}s', flush=True)
    print('DONE R2 asserted; FT conflicts counted (expect 0)')
