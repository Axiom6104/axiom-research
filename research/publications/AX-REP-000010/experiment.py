#!/usr/bin/env python3
"""gap_sat2.py (task 35/attempt 60). Self-contained. (2,2,0) Form2 x Form2, gamma=0, on odd parts.
Odd parts depend only on gaps, so G up to 30 is cheap. Asserts (exact integer arithmetic):
 P1: every Form2 odd part n has wt<=4 and t_n<=7/8, i.e. 8*(n-2^k) <= 7*2^k.
 P2: on every gamma=0 pair, both top gaps g1 <= 4.
 P3: on every gamma=0 pair, min(g1(a), g1(b)) == 1.
 R2: gamma=0 <=> a*b > 2^(k_a+k_b+1) (cross-check against clog definition).
Reports max wt(ab) per G, per shape pair, witnesses, #pairs with wt>8, and max over NEW pairs
(at least one factor not present at G=10) to test saturation. Finite evidence only."""
import time
wt = lambda n: bin(n).count('1')
clog = lambda n: (n - 1).bit_length()
flog = lambda n: n.bit_length() - 1

def g1(n):
    k = flog(n); r = n - (1 << k)
    return k - flog(r) if r else None

def odd_parts(G):
    F = {}
    def add(sh, p, v):
        if v > 1 and v not in F: F[v] = (sh, p)
    for k in range(1, 3 * G + 1): add('L', (k,), 2**k + 1)
    for a in range(1, G + 1):
        for b in range(1, G + 1): add('A', (a, b), 2**(a + b) + 2**b + 1)
    for al in range(1, G + 1):
        for be in range(al + 1, al + G + 1): add('B', (al, be), (2**al + 1) * (2**be + 1))
    for g in range(0, G + 1): add('C', (g,), 2**(4 + g) + 2**(1 + g) + 3)
    add('D', (), 135)
    return F

def run(G, old):
    F = odd_parts(G)
    for n in F:
        k = flog(n)
        assert n % 2 == 1 and wt(n) <= 4 and 8 * (n - (1 << k)) <= 7 * (1 << k), ('P1', n, F[n])
    global fails
    V = sorted(F); best = {}; viol = []; newmax = (0,); npairs = 0; fails = []
    for i in range(len(V)):
        a = V[i]; ka = flog(a); ga = g1(a)
        for j in range(i, len(V)):
            b = V[j]; kb = flog(b)
            gam0 = clog(a) + clog(b) - clog(a * b) == 0
            assert gam0 == (a * b > 1 << (ka + kb + 1)), ('R2', a, b)
            if not gam0: continue
            npairs += 1; gb = g1(b)
            if not (ga <= 4 and gb <= 4): fails.append(('P2', a, F[a], b, F[b]))
            if min(ga, gb) != 1: fails.append(('P3', a, F[a], b, F[b]))
            w = wt(a * b)
            s1, s2 = sorted((F[a][0], F[b][0]))
            key = (s1, s2)
            if key not in best or w > best[key][0]: best[key] = (w, a, F[a], b, F[b])
            if w > 8: viol.append((w, a, F[a], b, F[b]))
            if (a not in old or b not in old) and w > newmax[0]: newmax = (w, a, F[a], b, F[b])
    return F, best, viol, newmax, npairs

if __name__ == '__main__':
    t0 = time.time(); budget = 400.0
    old = set(odd_parts(10))
    print('ANCHOR', all(v in old for v in (3, 13, 15, 21, 135)), 'n_old', len(old))
    for G in (10, 12, 16, 20, 24, 30):
        if time.time() - t0 > budget: print('GUARD time before G=', G); break
        F, best, viol, newmax, npairs = run(G, old)
        print(f'G={G} nodd={len(F)} gamma0_pairs={npairs} overall_max={max(v[0] for v in best.values())}'
              f' n_wt>8={len(viol)} max_new_vs_G10={newmax}')
        for k in sorted(best): print('   ', k, best[k])
        if viol: print('   VIOL sample:', viol[:5])
        print(f'   P2/P3 lemma failures: {len(fails)}', fails[:5])
        print(f'   t={time.time()-t0:.1f}s', flush=True)
    print('DONE exactness asserts P1,R2 passed; P2/P3 failure counts printed per G')
