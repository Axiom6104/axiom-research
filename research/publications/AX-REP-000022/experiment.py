#!/usr/bin/env python3
"""dc4_gamma.py -- task 53. Formal Gamma-bound for the DC4 (all-level-1-atom) family.

For a = (a_1..a_j), a_i >= 1, X_i = 2^a_i + 1, P = prod X_i, A = sum a_i,
m = floor(log2 P) - A, Lf = j - m (formal level of v = 2^j P via atoms 2^(a+1)+2).
AX-IC-0008 implies  wt(P) <= 2^Lf  (Gamma-bound).  VIOL counts violations.
For m >= 1 tuples: search a bipartition with gamma=1 (m_S + m_T == m). If none (noG1),
test H-R: exists i with wt(P) <= wt(P / X_i).
Guards: pinned witnesses, 0<=m<=j-1, Lf split identity, DP cross-check (true level <= Lf,
AX-IC-0008) for v <= NDP. Exact integer arithmetic only. Finite evidence only.
"""
import sys, time
from itertools import combinations_with_replacement as cwr
from collections import Counter

T0 = time.time()
BUDGET = 45.0
BOX = {1: 40, 2: 40, 3: 32, 4: 32, 5: 32, 6: 22, 7: 16, 8: 12, 9: 10}
NDP = 3000

def wt(n):
    return bin(n).count("1")

def mval(P, A):
    return P.bit_length() - 1 - A

guard_fail = []

# ---- DP for 2-complexity (leaves are 2), even n <= NDP ----
INF = 10 ** 9
c = [INF] * (NDP + 1)
c[2] = 1
for n in range(4, NDP + 1, 2):
    best = INF
    for a in range(2, n // 2 + 1, 2):
        s = c[a] + c[n - a]
        if s < best:
            best = s
    d = 2
    while d * d <= n:
        if n % d == 0 and d % 2 == 0 and (n // d) % 2 == 0:
            s = c[d] + c[n // d]
            if s < best:
                best = s
        d += 1
    c[n] = best
for n, want in ((2, 1), (4, 2), (6, 3), (8, 3), (10, 4), (14, 5)):
    if c[n] != want:
        guard_fail.append(("DPpin", n, c[n], want))

def clog(n):
    return (n - 1).bit_length()

def true_level(v):
    return c[v] - (clog(v) - 1)

# ---- pinned witnesses ----
PINS = [((1, 2, 4, 8, 9), 16, 4), ((1, 2, 4, 8, 10), 16, 4), ((1, 2, 4, 8, 11), 16, 4),
        ((1, 2, 4), 8, 3), ((1, 1, 1), 4, 2)]
for tup, w0, L0 in PINS:
    P = 1
    for a in tup:
        P *= (1 << a) + 1
    Lf = len(tup) - mval(P, sum(tup))
    if wt(P) != w0 or Lf != L0:
        guard_fail.append(("PIN", tup, wt(P), Lf))

stats = {}
viol = []
hrfail = []
nog1_top = []
dpchk = Counter()
complete = {}
ident_bad = 0

for j in range(1, 10):
    amax = BOX[j]
    st = Counter()
    mx = {}
    done = True
    cnt = 0
    for tup in cwr(range(1, amax + 1), j):
        cnt += 1
        if (cnt & 4095) == 0 and time.time() - T0 > BUDGET:
            done = False
            break
        xs = [(1 << a) + 1 for a in tup]
        P = 1
        for x in xs:
            P *= x
        A = sum(tup)
        m = mval(P, A)
        if m < 0 or m > j - 1:
            guard_fail.append(("mrange", tup, m))
        Lf = j - m
        w = wt(P)
        st[("n", m)] += 1
        sl = w - (1 << Lf)
        key = m
        if key not in mx or sl > mx[key][0]:
            mx[key] = (sl, tup, w, Lf)
        if sl > 0:
            viol.append((tup, w, Lf))
        v = P << j
        if v <= NDP:
            tl = true_level(v)
            dpchk["n"] += 1
            if tl > Lf:
                dpchk["lev_gt_Lf"] += 1
                guard_fail.append(("DPlev", tup, tl, Lf))
            if w > (1 << tl):
                dpchk["axic_viol"] += 1
        if m == 0 or j == 1:
            continue
        # search gamma=1 bipartition; masks exclude last index (S <-> complement symmetry)
        half = 1 << (j - 1)
        prodS = [1] * half
        sumS = [0] * half
        found = False
        for mask in range(1, half):
            low = mask & -mask
            i = low.bit_length() - 1
            prev = mask ^ low
            prodS[mask] = prodS[prev] * xs[i]
            sumS[mask] = sumS[prev] + tup[i]
            PS = prodS[mask]
            mS = mval(PS, sumS[mask])
            PT = P // PS
            mT = mval(PT, A - sumS[mask])
            dm = m - mS - mT
            if dm not in (0, 1):
                guard_fail.append(("dm", tup, mask, dm))
            if dm == 0:
                # identity Lf = Lf(S)+Lf(T)-1+gamma with gamma=1
                nS = bin(mask).count("1")
                if (nS - mS) + (j - nS - mT) != Lf:
                    ident_bad += 1
                found = True
                break
        if found:
            st["g1"] += 1
            continue
        st["noG1"] += 1
        best = None
        for i in range(j):
            Q = P // xs[i]
            d = w - wt(Q)
            if best is None or d < best[0]:
                best = (d, i)
        if best[0] <= 0:
            st["noG1_HRok"] += 1
        else:
            st["noG1_HRfail"] += 1
            if len(hrfail) < 6:
                hrfail.append((tup, w, Lf, best[0]))
        if sl >= -1 and len(nog1_top) < 8:
            nog1_top.append((tup, w, Lf))
    stats[j] = (st, mx)
    complete[j] = done
    mxs = " ".join(f"m{k}:{mx[k][0]}@{mx[k][1]}" for k in sorted(mx))
    print(f"j={j} box<={amax} {'COMPLETE' if done else 'PARTIAL'} n={cnt} g1={st['g1']} "
          f"noG1={st['noG1']} HRok={st['noG1_HRok']} HRfail={st['noG1_HRfail']} "
          f"maxslack[{mxs}] t={time.time()-T0:.1f}s", flush=True)
    if not done:
        break

print(f"VIOL={len(viol)} {viol[:4]}")
print(f"noG1 near-tight (slack>=-1): {nog1_top}")
print(f"HRfail witnesses (tup,wt,Lf,min_i wt(P)-wt(P/Xi)): {hrfail}")
print(f"DPcheck {dict(dpchk)} ident_bad={ident_bad}")
gp = (not guard_fail) and ident_bad == 0
print(f"GUARDS {'PASS' if gp else 'FAIL ' + str(guard_fail[:5])} | complete j: "
      f"{[j for j in complete if complete[j]]}")
print("DONE. Exact iff GUARDS PASS (box-limited). Finite evidence only; not a proof of AX-IC-0008.")
