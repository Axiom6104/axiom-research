#!/usr/bin/env python3
"""gap_f130.py (task 39). Self-contained, stdlib only. Finite checks for lemma_G_grouping.md.

PART 1 (G3): sum-topped (1,3,0) with wt(u)=5.  w = u/2 = odd part of x+2, x a weight-4 Form2 value.
  Families (bit exponents of w, free params d'>=1, y>=1):
    B(al): {0, d', d'+al, d'+al+y, d'+2al+y}     (x = 2^d (2^al+1)(2^(al+y)+1), d = d'+1 >= 2)
    C    : {0, d', d'+1, d'+1+y, d'+4+y}         (x = 2^m+2^(e+1+g)+2^(e+1)+2^e, e=d'+1, g=y)
    D    : {0, d', d'+1, d'+2, d'+7}              (x = 135*2^(h+3), d' = h+2; d'>=1 superset)
  partner X = 2^s+1.  gamma0 := clog X + clog w - clog(Xw) == 0.
  Hand claims (lemma_G_grouping.md G3): gamma0 => family B with al<=2 (P2') and s<=5 (T1).
  FT (T=5, <=10 terms) + Shift Lemma (2 free params, eps in {0,1}^2, Dc=s+2al, K=Dc+5)
  => max wt over ALL gamma0 pairs == max over box d',y <= 2K+2.
PART 2: independent direct brute force (no FT) on a larger box, all families.
PART 3 (G2(e)): every multiset of j=3..8 level-1 odd parts 2^s+1 (s<=SMAX) with Gamma=2 has a
  bipartition whose (Gamma_S, Gamma_Sc, gamma) pattern is not (0,2,0)/(2,0,0); and j=8 never has Gamma=2.
Exactness: closed formulas asserted against exponent lists; R2 asserted; anchors asserted;
  hand claims counted then asserted at the end (so the receipt shows the counts first).
Finite evidence only; the universal statements rest on the hand lemmas."""
import itertools, time
wt = lambda n: bin(n).count('1')
clog = lambda n: (n - 1).bit_length()
flog = lambda n: n.bit_length() - 1
T = 5

def fam(name, p):
    """exponent list [(c, e_d, e_y)] and closed formula f(d', y) for w."""
    if name == 'B':
        al = p
        ex = [(0, 0, 0), (0, 1, 0), (al, 1, 0), (al, 1, 1), (2 * al, 1, 1)]
        f = lambda d1, y: (2**(d1 + 1) * (2**al + 1) * (2**(al + y) + 1) + 2) // 2
        free_y = True
    elif name == 'C':
        ex = [(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1), (4, 1, 1)]
        def f(d1, y):
            e, g = d1 + 1, y; m = e + 4 + g
            return (2**m + 2**(e + 1 + g) + 2**(e + 1) + 2**e + 2) // 2
        free_y = True
    elif name == 'D':
        ex = [(0, 0, 0), (0, 1, 0), (1, 1, 0), (2, 1, 0), (7, 1, 0)]
        f = lambda d1, y: (135 * 2**(d1 + 1) + 2) // 2
        free_y = False
    return ex, f, free_y

def exps(ex, d1, y):
    return [c + ed * d1 + ey * y for c, ed, ey in ex]

def val(E):
    return sum(1 << p for p in E)

def stats(X, w):
    n = X * w
    g0 = (clog(X) + clog(w) - clog(n) == 0)
    assert g0 == (n > 1 << (flog(X) + flog(w) + 1)), ('R2', X, w)
    return wt(n), g0

def ltype(pa, pb):
    E = sorted((x + v, (i, j)) for i, x in enumerate(pa) for j, v in enumerate(pb))
    return (tuple(e[1] for e in E), tuple(min(E[t][0] - E[t - 1][0], T) for t in range(1, len(E))))

def ctype(pa, pb):
    E = sorted(x + v for x in pa for v in pb)
    return tuple(min(E[t] - E[t - 1], T) for t in range(1, len(E)))

def step(y, z, fy, fz, K):
    if fy and fz:
        if y > K + 1 and z > K + 1: return (y - 1, z - 1)
        if z <= K + 1 and y > 2 * K + 2: return (y - 1, z)
        if y <= K + 1 and z > 2 * K + 2: return (y, z - 1)
        return None
    if fy and y > 2 * K + 2: return (y - 1, z)
    if fz and z > 2 * K + 2: return (y, z - 1)
    return None

def topruns(n):
    b = bin(n)[2:]
    return len(b) - len(b.lstrip('1'))

if __name__ == '__main__':
    t0 = time.time()
    # ---------- formula exactness ----------
    FAMS = [('B', al) for al in range(1, 9)] + [('C', 0), ('D', 0)]
    for name, p in FAMS:
        ex, f, fy = fam(name, p)
        for d1 in range(1, 40):
            for y in (range(1, 40) if fy else [1]):
                E = exps(ex, d1, y)
                assert len(set(E)) == 5, ('distinct', name, p, d1, y)
                w = val(E)
                assert w == f(d1, y), ('formula', name, p, d1, y)
                assert w % 2 == 1 and wt(w) == 5, ('wt5', name, p, d1, y)
    # anchors: 62 = 2*31 (x=60=B(d=2,al=1,be=2)); 3*31=93; known wt(9*u) for x=15*2^5: 135*32+18
    assert fam('B', 1)[1](1, 1) == 31 and stats(3, 31) == (wt(93), True)
    assert wt(9 * (15 * 2**5 + 2)) == 6
    print('formula/anchor asserts passed')

    # ---------- PART 1a: sanity box for hand exclusions P2' (C,D excluded; al<=2) and T1 (s<=5, run>=s) ----------
    bad_P2 = []; bad_T1 = []; runfail = 0; ng0_sanity = 0
    for s in range(1, 11):
        X = 2**s + 1
        for name, p in FAMS:
            ex, f, fy = fam(name, p)
            for d1 in range(1, 25):
                for y in (range(1, 25) if fy else [1]):
                    w = val(exps(ex, d1, y))
                    W, g0 = stats(X, w)
                    if not g0: continue
                    ng0_sanity += 1
                    if name != 'B' or p > 2: bad_P2.append((s, name, p, d1, y))
                    if s > 5: bad_T1.append((s, name, p, d1, y))
                    if topruns(w) < s: runfail += 1
    print(f"PART1a sanity: gamma0 pairs={ng0_sanity}  P2' violations={len(bad_P2)} {bad_P2[:5]}  "
          f"T1(s<=5) violations={len(bad_T1)} {bad_T1[:5]}  toprun<s count={runfail}")

    # ---------- PART 1b: FT + Shift box for B, al in {1,2}, s in 1..5 ----------
    coarse = {}; ftconf = 0; shiftchk = 0; shiftfail = 0; ng0 = 0; overall = 0; wit = None
    bykey = {}; maxBnd = 0; minreal = 0
    for s in range(1, 6):
        X = 2**s + 1; pa = [0, s]
        for al in (1, 2):
            ex, f, fy = fam('B', al)
            Dc = s + 2 * al; K = Dc + 5; Bnd = 2 * K + 2; maxBnd = max(maxBnd, Bnd)
            ext = Bnd + 8
            seen_l = {}
            for d1 in range(1, ext + 1):
                for y in range(1, ext + 1):
                    pb = exps(ex, d1, y); w = val(pb)
                    W, g0 = stats(X, w)
                    ct = ctype(pa, pb); r = coarse.get(ct)
                    if r is None: coarse[ct] = (W, g0)
                    elif r != (W, g0): ftconf += 1
                    nx = step(d1, y, True, True, K)
                    if nx is not None:
                        shiftchk += 1
                        pb2 = exps(ex, *nx)
                        if ltype(pa, pb) != ltype(pa, pb2) or stats(X, val(pb2)) != (W, g0):
                            shiftfail += 1
                    inbox = d1 <= Bnd and y <= Bnd
                    if g0 and inbox:
                        ng0 += 1
                        lt = ltype(pa, pb)
                        seen_l[lt] = min(seen_l.get(lt, 10**9), max(d1, y))
                        key = (s, al)
                        if W > bykey.get(key, (0,))[0]: bykey[key] = (W, d1, y, w)
                        if W > overall: overall = W; wit = (s, al, d1, y, X, w)
                    if g0 and not inbox:
                        a, b = d1, y
                        while True:
                            nx2 = step(a, b, True, True, K)
                            if nx2 is None: break
                            a, b = nx2
                        assert a <= Bnd and b <= Bnd
                        if stats(X, val(exps(ex, a, b))) != (W, g0): shiftfail += 1
            if seen_l: minreal = max(minreal, max(seen_l.values()))
    print(f'PART1b: max box 2K+2={maxBnd}; gamma0 pairs in box={ng0}; coarse types={len(coarse)}; '
          f'FT conflicts={ftconf}; shift steps={shiftchk} failures={shiftfail}; max min-realization={minreal}')
    print(f'PART1b OVERALL max wt over gamma0 = {overall} wit={wit}')
    for k in sorted(bykey): print('    (s,al)=', k, bykey[k])

    # ---------- PART 2: direct brute force, all families, larger box (independent of FT/Shift) ----------
    mx2 = 0; w2 = None; n2 = 0; hist = {}
    for s in range(1, 9):
        X = 2**s + 1
        for name, p in FAMS:
            ex, f, fy = fam(name, p)
            for d1 in range(1, 61):
                for y in (range(1, 61) if fy else [1]):
                    W, g0 = stats(X, f(d1, y))
                    if g0:
                        n2 += 1; hist[W] = hist.get(W, 0) + 1
                        if W > mx2: mx2 = W; w2 = (s, name, p, d1, y)
    print(f'PART2 direct: gamma0 pairs={n2} max wt={mx2} wit={w2} hist={sorted(hist.items())}')

    # ---------- PART 3: Lemma G2(e) exact check over level-1 multisets ----------
    SMAX = 9
    def Gam(us):
        P = 1
        for u in us: P *= u
        return sum(clog(u) for u in us) - clog(P)
    resid = 0; cnt = {}; j8_gamma2 = 0; patterns = {}
    for j in range(3, 9):
        for ms in itertools.combinations_with_replacement(range(1, SMAX + 1), j):
            us = [2**s + 1 for s in ms]
            G = Gam(us)
            if G != 2: continue
            if j == 8: j8_gamma2 += 1; continue
            cnt[j] = cnt.get(j, 0) + 1
            good = False
            for mask in range(1, 2**(j - 1)):   # element j-1 always in Sc => each split once
                S = [us[i] for i in range(j) if mask >> i & 1]
                Sc = [us[i] for i in range(j) if not mask >> i & 1]
                gS, gC = Gam(S), Gam(Sc); g = G - gS - gC
                assert g in (0, 1) and gS >= 0 and gC >= 0
                pat = (1 + gS, 1 + gC, g)
                if pat in ((1, 3, 0), (3, 1, 0)): continue
                assert pat in ((1, 2, 1), (2, 1, 1), (2, 2, 0)), pat
                patterns[pat] = patterns.get(pat, 0) + 1
                good = True; break
            if not good: resid += 1
    print(f'PART3 (e): Gamma=2 multisets by j={cnt}  residual(no good split)={resid}  j=8 with Gamma=2: {j8_gamma2}  '
          f'first-good patterns={patterns}')

    # ---------- final hard asserts on hand claims ----------
    assert not bad_P2 and not bad_T1 and runfail == 0, 'hand exclusion P2\'/T1 contradicted'
    assert ftconf == 0 and shiftfail == 0, 'FT/Shift contradicted'
    assert resid == 0 and j8_gamma2 == 0, 'Lemma G2(e) contradicted'
    print(f't={time.time()-t0:.1f}s')
    print('DONE all asserts passed; PASS iff OVERALL<=8 (expected 6) and PART2 max<=8')
