#!/usr/bin/env python3
"""dcr_hrg.py -- task 54, Campaign 26. Pure stdlib, exact integers, always exits 0. Finite evidence only.

PART A (Gamma family, see dc4_gamma_receipt.md s2). For a = (a_1..a_j) nondecreasing, X_i = 2^a_i+1,
P = prod X_i, A = sum a, m = floor(log2 P) - A, Lf = j - m. Gamma-bound: wt(P) <= 2^Lf (VIOL).
For m>=1 tuples with no gamma=1 bipartition (noG1), test
   HR  : exists i, wt(P) <= wt(P/X_i)
   HRG : exists proper nonempty S, wt(P) <= 2^(Lf(S)-1) * wt(P/P_S)      (Lf(S) = |S| - m_S)
HRG for some S (or a gamma=1 split) proves the Gamma-bound by strong induction on j.
Guard: for gamma=0 splits, Lf(S) + Lf(T) == Lf + 1 (IDBAD).

PART B (DCR per-Y, see dc4_gamma_receipt.md s3). Exact enumeration of all even values of level <= 3
(level(v) = ||v|| - clog v + 1, leaves = 2, ops +,x) up to K leaves. For every level-3 Z (not pow2) and each
DCR Y in {14,..,194} with W = Y-2, if the split is crossing (Z*W <= 2^(Kc-1) < Z*Y, Kc = clogZ + clogY):
   record wt(ZY); check Lemma DCC bound (DCCV) and Lemma DCR-w bound wt(ZY) <= 3wt(Z) - clogY + 1 (DCRWV);
   count wt(ZY) > 16 (OVER16; >0 = DCR split not closable by wt alone, NOT a counterexample by itself).
Also: Theorem L3 check (wt <= 8 at level 3, L3V), tight level-3 (wt 8) odd-part census.
GUARDS B: DP exact ||n|| for even n <= 3000 vs enumeration (level <= 3), pinned level-3 wt-8 values.
"""
import sys
import time
from bisect import bisect_right
from collections import Counter
from itertools import combinations, combinations_with_replacement as cwr

T0 = time.time()
BUDGET_A = 35.0
BUDGET_B = 50.0
BOX = {1: 64, 2: 64, 3: 48, 4: 40, 5: 32, 6: 26, 7: 20, 8: 16, 9: 13, 10: 11, 11: 9, 12: 8}
NDP = 3000
LM = 3
KMAX = 60
MAXVALS = 2500000


def wt(n):
    return bin(n).count("1")


def clg(n):
    return (n - 1).bit_length()


def mval(P, A):
    return P.bit_length() - 1 - A


def oddpart(n):
    while n % 2 == 0:
        n //= 2
    return n


def oddfac(n):
    n = oddpart(n)
    f, p = [], 3
    while p * p <= n and p < 200000:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 2
    if n > 1:
        f.append(n)
    return f


# ======================= PART A =======================
def part_a():
    print("=== PART A: Gamma-bound, HR / HRG on no-gamma1 tuples ===", flush=True)
    gfail = []
    tA = time.time()
    viol = []
    idbad = 0
    hrg_fail = []
    hr_fail_ex = []
    sizehist = Counter()
    complete = []
    for j in range(1, 13):
        amax = BOX[j]
        st = Counter()
        done = True
        cnt = 0
        for tup in cwr(range(1, amax + 1), j):
            cnt += 1
            if (cnt & 2047) == 0 and time.time() - tA > BUDGET_A:
                done = False
                break
            xs = [(1 << a) + 1 for a in tup]
            P = 1
            for x in xs:
                P *= x
            A = sum(tup)
            m = mval(P, A)
            if m < 0 or m > j - 1:
                gfail.append(("mrange", tup, m))
            Lf = j - m
            w = wt(P)
            if w > (1 << Lf):
                viol.append((tup, w, Lf))
            if m == 0 or j == 1:
                continue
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
                mS = mval(prodS[mask], sumS[mask])
                mT = mval(P // prodS[mask], A - sumS[mask])
                dm = m - mS - mT
                if dm not in (0, 1):
                    gfail.append(("dm", tup, mask, dm))
                if dm == 0:
                    found = True
                    break
            if found:
                st["g1"] += 1
                continue
            st["noG1"] += 1
            # HR / HRG by increasing |S|
            okS = None
            for s in range(1, j):
                for S in combinations(range(j), s):
                    PS = 1
                    aS = 0
                    for i in S:
                        PS *= xs[i]
                        aS += tup[i]
                    mS = mval(PS, aS)
                    LfS = s - mS
                    PT = P // PS
                    mT = mval(PT, A - aS)
                    LfT = (j - s) - mT
                    if LfS + LfT != Lf + 1:
                        idbad += 1
                    if w <= (1 << (LfS - 1)) * wt(PT):
                        okS = (s, tuple(tup[i] for i in S), LfS)
                        break
                if okS is not None:
                    break
            if okS is None:
                st["HRGfail"] += 1
                if len(hrg_fail) < 12:
                    hrg_fail.append((tup, w, Lf))
            else:
                sizehist[(j, okS[0])] += 1
                if okS[0] == 1:
                    st["HRok"] += 1
                else:
                    st["HRfail_HRGok"] += 1
                    if len(hr_fail_ex) < 16:
                        hr_fail_ex.append((tup, w, Lf, okS[1], okS[2]))
        if done:
            complete.append(j)
        print(f"A j={j} box<={amax} {'COMPLETE' if done else 'PARTIAL'} n={cnt} g1={st['g1']} "
              f"noG1={st['noG1']} HRok={st['HRok']} HRfail_HRGok={st['HRfail_HRGok']} "
              f"HRGfail={st['HRGfail']} t={time.time()-T0:.1f}s", flush=True)
        if not done:
            break
    print(f"A VIOL={len(viol)} {viol[:4]}")
    print(f"A minimal |S| histogram (j,|S|):count {sorted(sizehist.items())}")
    print(f"A HR-fail but HRG-ok examples (tup,wt,Lf,S,Lf(S)): {hr_fail_ex}")
    print(f"A HRGfail witnesses (tup,wt,Lf): {hrg_fail}")
    gpa = (not gfail) and idbad == 0
    print(f"A GUARDS {'PASS' if gpa else 'FAIL ' + str(gfail[:4]) + ' idbad=' + str(idbad)} "
          f"complete j: {complete}", flush=True)


# ======================= PART B =======================
def dp_table(n0):
    INF = 10 ** 9
    c = [INF] * (n0 + 1)
    c[2] = 1
    for n in range(4, n0 + 1, 2):
        best = INF
        for a in range(2, n // 2 + 1, 2):
            s = c[a] + c[n - a]
            if s < best:
                best = s
        d = 2
        while d * d <= n:
            if n % d == 0 and (n // d) % 2 == 0:
                s = c[d] + c[n // d]
                if s < best:
                    best = s
            d += 2
        c[n] = best
    return c


def part_b():
    print("=== PART B: level<=3 enumeration, DCR per-Y check ===", flush=True)
    tB = time.time()
    gfail = []
    c = dp_table(NDP)
    for n, want in ((2, 1), (4, 2), (6, 3), (8, 3), (10, 4), (14, 5)):
        if c[n] != want:
            gfail.append(("DPpin", n, c[n], want))
    seen = {2: 1}
    srt = [None, [2]]
    kdone = 1
    reason = "KMAX"
    for k in range(2, KMAX + 1):
        lo = (1 << (k - LM)) if k > LM else 0
        new = set()
        timeout = False
        for b in range(1, min(LM, k - 1) + 1):
            if b > k - b:
                break
            xsl = srt[k - b]
            for y in srt[b]:
                for x in xsl:
                    v = x + y
                    if v > lo and v not in seen:
                        new.add(v)
        for a in range(1, k // 2 + 1):
            ys = srt[k - a]
            for x in srt[a]:
                if time.time() - tB > BUDGET_B:
                    timeout = True
                    break
                j0 = bisect_right(ys, lo // x)
                for i in range(j0, len(ys)):
                    v = x * ys[i]
                    if v not in seen:
                        new.add(v)
            if timeout:
                break
        if timeout:
            reason = "time"
            break
        if len(seen) + len(new) > MAXVALS:
            reason = "maxvals"
            break
        for v in new:
            seen[v] = k
        srt.append(sorted(new))
        kdone = k
    print(f"B enumeration K_done={kdone} stop={reason} values={len(seen)} t={time.time()-T0:.1f}s",
          flush=True)

    def level(v):
        return seen[v] - clg(v) + 1

    # guard C1: exact ||n|| for even n <= NDP whose DP level <= 3 and DP complexity <= kdone
    c1bad = []
    for n in range(2, NDP + 1, 2):
        lv = c[n] - clg(n) + 1
        if lv <= LM and c[n] <= kdone:
            if seen.get(n) != c[n]:
                c1bad.append((n, c[n], seen.get(n)))
        if n in seen and seen[n] != c[n]:
            c1bad.append((n, c[n], seen[n]))
    if c1bad:
        gfail.append(("C1", c1bad[:4]))
    if kdone >= 20:
        for pv in (2040, 9720, 134640):
            if pv not in seen or level(pv) != 3 or wt(pv) != 8:
                gfail.append(("PIN", pv, seen.get(pv)))
    else:
        gfail.append(("Ktoo_small", kdone))

    YS = (14, 42, 74, 82, 98, 134, 146, 194)
    lvcnt = Counter()
    l3v = []
    tight = {}
    w7 = Counter()
    stats = Counter()
    mx = {}
    over = []
    tightY = Counter()
    for Z, k in seen.items():
        L = k - clg(Z) + 1
        lvcnt[L] += 1
        if L != 3:
            continue
        w = wt(Z)
        if w > 8:
            l3v.append(Z)
        if w == 8:
            o = oddpart(Z)
            if o not in tight or k < tight[o]:
                tight[o] = k
        if w == 7:
            w7[oddpart(Z)] += 1
        if Z & (Z - 1) == 0:
            continue
        cz = clg(Z)
        for Y in YS:
            W = Y - 2
            cy = clg(Y)
            Kc = cz + cy
            v = Z * Y
            if not (Z * W <= (1 << (Kc - 1)) < v):
                continue
            if clg(v) != Kc:
                gfail.append(("gamma", Z, Y))
                continue
            wv = wt(v)
            stats[("n", Y)] += 1
            if wv > wt(Z * W) + w - cy + 1:
                stats["DCCV"] += 1
            if wv > 3 * w - cy + 1:
                stats["DCRWV"] += 1
            if wv > 16:
                stats["OVER16"] += 1
                if len(over) < 6:
                    over.append((Z, Y, wv))
            if 3 * w - cy + 1 > 16:
                stats[("resid", Y)] += 1
            key = (Y, w)
            if key not in mx or wv > mx[key][0] or (wv == mx[key][0] and Z < mx[key][1]):
                mx[key] = (wv, Z)
    print(f"B levels {dict(sorted(lvcnt.items()))}  L3V(wt>8 at level 3)={len(l3v)} {l3v[:4]}")
    print(f"B DCR crossing pairs per Y: {[(Y, stats[('n', Y)]) for Y in YS]}")
    print(f"B residual (lemma DCR-w not enough) per Y: {[(Y, stats[('resid', Y)]) for Y in YS]}")
    print(f"B DCCV={stats['DCCV']} DCRWV={stats['DCRWV']} OVER16={stats['OVER16']} {over}")
    print("B max wt(ZY) per (Y, wtZ) [wt, smallest Z]:")
    for Y in YS:
        row = " ".join(f"w{w}:{mx[(Y, w)][0]}@{mx[(Y, w)][1]}" for w in range(2, 9) if (Y, w) in mx)
        print(f"   Y={Y}: {row}")
    to = sorted(tight.items(), key=lambda t: (t[1], t[0]))
    print(f"B tight level-3 (wt 8): distinct odd parts={len(tight)}; wt7 odd parts={len(w7)}")
    print("B tight odd parts by min ||.|| (first 30): " +
          "; ".join(f"{o}[{k}]={'*'.join(map(str, oddfac(o)))}" for o, k in to[:30]))
    gpb = not gfail
    print(f"B GUARDS {'PASS' if gpb else 'FAIL ' + str(gfail[:4])} K_done={kdone}", flush=True)


def main():
    try:
        part_a()
    except Exception as e:  # noqa
        print(f"A ERROR {type(e).__name__}: {e}", flush=True)
    try:
        part_b()
    except MemoryError:
        print("B ERROR MemoryError", flush=True)
    except Exception as e:  # noqa
        print(f"B ERROR {type(e).__name__}: {e}", flush=True)
    print(f"DONE t={time.time()-T0:.1f}s. Exact iff GUARDS PASS. Finite evidence only; "
          "not a proof of AX-IC-0008.", flush=True)


if __name__ == "__main__":
    main()
    sys.exit(0)
