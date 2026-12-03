#!/usr/bin/env python3
"""dcr_core.py -- task 55, Campaign 26. Pure stdlib, exact integers, always exits 0. Finite evidence only.
See dcr_hrg_receipt.md s3.2-3.3.

PART A2 (Gamma family core census). Tuples a=(a_1<=..<=a_j), X_i=2^a_i+1, P=prod, A=sum a,
m=floor(log2 P)-A, Lf=j-m. Gamma-bound: wt(P)<=2^Lf. Each tuple is classified by the first PROVED reduction:
  base (j=1) | M0 (m=0 => every split gamma=1) | G1 (some gamma=1 split) | R0 (a_max >= bitlen(P/X_max);
  then wt(P)=2wt(P/X_max)) | TB (wt(P) <= bitlen(P)-(a_1-1) <= 2^Lf) | CORE.
Only CORE needs HR/HRG. For CORE we report HR (|S|=1), HRG pair, HRG larger, HRGfail.
Guards: dm in {0,1}; R0 identity wt(P)==2wt(Q); TB bound valid (w <= tb).

PART B2 (DCR regroup). Exact enumeration of level<=3 values to KMAX leaves (as dcr_hrg.py), now also
storing ONE minimal tree's flattened non-power factor list (sum-topped factors). For each DCR residual pair
(level-3 Z, Y in DCR list, crossing, 3wt(Z)-clogY+1 > 16) test, over bipartitions S|T of
factors(Z)+[Y], with formal level f = leaves - clog(prod) + 1:
  TBv : wt(v) <= bitlen(v) - tz(v) <= 16 (trivial, unconditional)
  G1C : some split with fS,fT<=3 and fS+fT<=4 (UNCONDITIONAL given Cor2/Cor4/Thm L3)
  HRGD: some side T with fT<=4 and wt(v)*2^fT <= 16*wt(P_T) (reduction under least-counterexample hyp.)
  OPEN: none of the above.
Guards: DP ||n|| for even n<=3000; pins; FACBAD (factor leaves + log2(pow2 part) == ||Z||);
CLV (wt(P_S)>2^fS for a side with fS<=3: would contradict L3/Cor2/Cor4 or reveal a bug).
"""
import sys
import time
from bisect import bisect_right
from collections import Counter
from itertools import combinations, combinations_with_replacement as cwr

T0 = time.time()
BUDGET_A = 60.0
BUDGET_B = 90.0
BOX = {1: 64, 2: 64, 3: 48, 4: 40, 5: 36, 6: 30, 7: 22, 8: 18, 9: 15, 10: 12, 11: 10, 12: 9, 13: 8, 14: 7}
NDP = 3000
LM = 3
KMAX = 60
MAXVALS = 2500000
YS = (14, 42, 74, 82, 98, 134, 146, 194)


def wt(n):
    return bin(n).count("1")


def clg(n):
    return (n - 1).bit_length()


def mval(P, A):
    return P.bit_length() - 1 - A


def tz(n):
    return (n & -n).bit_length() - 1


# ======================= PART A2 =======================
def part_a():
    print("=== PART A2: Gamma-bound core census ===", flush=True)
    tA = time.time()
    gfail = []
    viol = []
    core_ex = []
    core_hrfail = []
    core_hrgfail = []
    complete = []
    tot = Counter()
    for j in range(1, 15):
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
            if j == 1:
                st["base"] += 1
                continue
            if m == 0:
                st["M0"] += 1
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
                st["G1"] += 1
                continue
            Q = P // xs[-1]
            if tup[-1] >= Q.bit_length():
                if w != 2 * wt(Q):
                    gfail.append(("R0", tup))
                st["R0"] += 1
                continue
            tb = P.bit_length() - (tup[0] - 1)
            if w > tb:
                gfail.append(("TB", tup))
            if tb <= (1 << Lf):
                st["TB"] += 1
                continue
            st["CORE"] += 1
            okS = None
            for s in range(1, j):
                for S in combinations(range(j), s):
                    PS = 1
                    aS = 0
                    for i in S:
                        PS *= xs[i]
                        aS += tup[i]
                    LfS = s - mval(PS, aS)
                    if w <= (1 << (LfS - 1)) * wt(P // PS):
                        okS = (s, tuple(tup[i] for i in S), LfS)
                        break
                if okS is not None:
                    break
            rec = (tup, w, Lf, tb, okS)
            if okS is None:
                st["CORE_HRGfail"] += 1
                if len(core_hrgfail) < 12:
                    core_hrgfail.append(rec)
            elif okS[0] == 1:
                st["CORE_HR"] += 1
            elif okS[0] == 2:
                st["CORE_pair"] += 1
                if len(core_hrfail) < 20:
                    core_hrfail.append(rec)
            else:
                st["CORE_big"] += 1
                if len(core_hrfail) < 20:
                    core_hrfail.append(rec)
            if len(core_ex) < 40:
                core_ex.append(rec)
        tot.update(st)
        if done:
            complete.append(j)
        print(f"A2 j={j} box<={amax} {'COMPLETE' if done else 'PARTIAL'} n={cnt} M0={st['M0']} G1={st['G1']} "
              f"R0={st['R0']} TB={st['TB']} CORE={st['CORE']} [HR={st['CORE_HR']} pair={st['CORE_pair']} "
              f"big={st['CORE_big']} HRGfail={st['CORE_HRGfail']}] t={time.time()-T0:.1f}s", flush=True)
        if not done:
            break
    print(f"A2 VIOL={len(viol)} {viol[:4]}")
    print(f"A2 totals {dict(sorted(tot.items()))}")
    print(f"A2 CORE examples (tup,wt,Lf,tb,S): {core_ex}")
    print(f"A2 CORE needing |S|>=2 (tup,wt,Lf,tb,S): {core_hrfail}")
    print(f"A2 CORE HRGfail: {core_hrgfail}")
    ok = not gfail
    print(f"A2 GUARDS {'PASS' if ok else 'FAIL ' + str(gfail[:4])} complete j: {complete}", flush=True)


# ======================= PART B2 =======================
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
    print("=== PART B2: DCR regroup test ===", flush=True)
    tB = time.time()
    gfail = []
    c = dp_table(NDP)
    for n, want in ((2, 1), (4, 2), (6, 3), (8, 3), (10, 4), (14, 5)):
        if c[n] != want:
            gfail.append(("DPpin", n, c[n], want))
    for Y in YS:
        if c[Y] - clg(Y) + 1 != 2:
            gfail.append(("Ylevel", Y, c[Y]))
    seen = {2: 1}
    fac = {2: ()}
    srt = [None, [2]]
    kdone = 1
    reason = "KMAX"
    for k in range(2, KMAX + 1):
        lo = (1 << (k - LM)) if k > LM else 0
        new = {}
        timeout = False
        for b in range(1, min(LM, k - 1) + 1):
            if b > k - b:
                break
            xsl = srt[k - b]
            for y in srt[b]:
                for x in xsl:
                    v = x + y
                    if v > lo and v not in seen and v not in new:
                        new[v] = () if (v & (v - 1)) == 0 else (v,)
        for a in range(1, k // 2 + 1):
            ys = srt[k - a]
            for x in srt[a]:
                if time.time() - tB > BUDGET_B:
                    timeout = True
                    break
                fx = fac[x]
                j0 = bisect_right(ys, lo // x)
                for i in range(j0, len(ys)):
                    y = ys[i]
                    v = x * y
                    if v not in seen and v not in new:
                        new[v] = fx + fac[y]
            if timeout:
                break
        if timeout:
            reason = "time"
            break
        if len(seen) + len(new) > MAXVALS:
            reason = "maxvals"
            break
        for v, f in new.items():
            seen[v] = k
            fac[v] = f
        srt.append(sorted(new))
        kdone = k
    print(f"B2 enumeration K_done={kdone} stop={reason} values={len(seen)} t={time.time()-T0:.1f}s", flush=True)

    c1bad = []
    for n in range(2, NDP + 1, 2):
        lv = c[n] - clg(n) + 1
        if lv <= LM and c[n] <= kdone and seen.get(n) != c[n]:
            c1bad.append((n, c[n], seen.get(n)))
        if n in seen and seen[n] != c[n]:
            c1bad.append((n, c[n], seen[n]))
    if c1bad:
        gfail.append(("C1", c1bad[:4]))
    if kdone >= 20:
        for pv in (2040, 9720, 134640):
            if pv not in seen or seen[pv] - clg(pv) + 1 != 3 or wt(pv) != 8:
                gfail.append(("PIN", pv, seen.get(pv)))
    else:
        gfail.append(("Ktoo_small", kdone))

    stats = Counter()
    tab = Counter()
    open_ex = []
    clv = []
    facbad = 0
    nfac_hist = Counter()
    for Z, k in seen.items():
        if k - clg(Z) + 1 != 3 or (Z & (Z - 1)) == 0:
            continue
        w = wt(Z)
        cz = clg(Z)
        fz = fac[Z]
        # FACBAD guard: leaves of factors + log2(power-of-2 part) == ||Z||
        pf = 1
        kf = 0
        for f in fz:
            if f not in seen:
                facbad += 1
                break
            pf *= f
            kf += seen[f]
        if Z % pf != 0:
            facbad += 1
            continue
        p2 = Z // pf
        if p2 & (p2 - 1) or kf + p2.bit_length() - 1 != k:
            facbad += 1
            continue
        for Y in YS:
            cy = clg(Y)
            if 3 * w - cy + 1 <= 16:
                continue
            W = Y - 2
            Kc = cz + cy
            v = Z * Y
            if not (Z * W <= (1 << (Kc - 1)) < v):
                continue
            key = (Y, w)
            tab[(key, "n")] += 1
            wv = wt(v)
            if v.bit_length() - tz(v) <= 16:
                tab[(key, "TBv")] += 1
                continue
            F = list(fz) + [Y]
            kk = [seen[f] for f in fz] + [c[Y]]
            nF = len(F)
            nfac_hist[nF] += 1
            Ftot = pf * Y
            ktot = kf + c[Y]
            half = 1 << (nF - 1)   # masks over Z-factors only (Y always in T)
            pS = [1] * half
            kS = [0] * half
            g1c = False
            hrgd = False
            for mask in range(1, half):
                low = mask & -mask
                i = low.bit_length() - 1
                prev = mask ^ low
                pS[mask] = pS[prev] * F[i]
                kS[mask] = kS[prev] + kk[i]
                PS = pS[mask]
                PT = Ftot // PS
                fS = kS[mask] - clg(PS) + 1
                fT = (ktot - kS[mask]) - clg(PT) + 1
                for P_, f_ in ((PS, fS), (PT, fT)):
                    if f_ <= 3 and wt(P_) > (1 << f_):
                        if len(clv) < 6:
                            clv.append((Z, Y, P_, f_))
                        stats["CLV"] += 1
                if fS <= 3 and fT <= 3 and fS + fT <= 4:
                    g1c = True
                    if wv > (1 << (fS + fT)):
                        stats["CLV"] += 1
                    break
                if (fT <= 4 and wv * (1 << fT) <= 16 * wt(PT)) or \
                   (fS <= 4 and wv * (1 << fS) <= 16 * wt(PS)):
                    hrgd = True
            if g1c:
                tab[(key, "G1C")] += 1
            elif hrgd:
                tab[(key, "HRGD")] += 1
            else:
                tab[(key, "OPEN")] += 1
                if len(open_ex) < 20:
                    open_ex.append((Z, Y, wv, fz))
    print(f"B2 FACBAD={facbad} CLV={stats['CLV']} {clv[:4]} nfactors(incl Y) hist {sorted(nfac_hist.items())}")
    print("B2 residual (Y,wZ): n TBv G1C HRGD OPEN")
    keys = sorted({kk_[0] for kk_ in tab})
    totals = Counter()
    for key in keys:
        row = [tab[(key, s)] for s in ("n", "TBv", "G1C", "HRGD", "OPEN")]
        for s, x in zip(("n", "TBv", "G1C", "HRGD", "OPEN"), row):
            totals[s] += x
        print(f"   {key}: {row}")
    print(f"B2 totals {dict(totals)}")
    print(f"B2 OPEN examples (Z,Y,wt v,factors(Z)): {open_ex}")
    ok = not gfail and facbad == 0 and stats["CLV"] == 0
    print(f"B2 GUARDS {'PASS' if ok else 'FAIL ' + str(gfail[:4])} K_done={kdone} t={time.time()-T0:.1f}s",
          flush=True)


def main():
    try:
        part_a()
    except Exception as e:  # noqa
        print(f"A2 ERROR {type(e).__name__}: {e}", flush=True)
    try:
        part_b()
    except MemoryError:
        print("B2 ERROR MemoryError", flush=True)
    except Exception as e:  # noqa
        print(f"B2 ERROR {type(e).__name__}: {e}", flush=True)
    print(f"DONE t={time.time()-T0:.1f}s. Exact iff GUARDS PASS. Finite evidence only; "
          "not a proof of AX-IC-0008.", flush=True)


if __name__ == "__main__":
    main()
    sys.exit(0)
