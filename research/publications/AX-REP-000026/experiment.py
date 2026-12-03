#!/usr/bin/env python3
"""dcr_b3.py -- task 59, Campaign 26. Pure stdlib, exact integers, always exits 0. Finite evidence only.

Light, B-only successor of dcr_core2.py Part B3 (dcr_core2 never produced a receipt; dcr_a4 (Part A only,
55 s) did). One total budget of 58 s: enumeration is capped at ENUM_BUDGET, the pair loop at the rest.

PART B3 (DCR, all minimal factorizations). Exact level<=3 enumeration up to KMAX leaves (as dcr_core.py, exp 19).
Residual crossing pairs (Z level 3, Y in YS, 3wt(Z)-clog(Y)+1>16, Z*W <= 2^(Kc-1) < Z*Y, odd part of v
longer than 16 bits) that are NOT closed by the stored-tree G1C regroup should be exactly the 7020 HRGD pairs
of exp 19 (guard RES7020, reported, not fatal).
For each such pair, enumerate ALL minimal factorizations Z = 2^e * prod f_i (e + sum ||f_i|| = ||Z||) by
recursive divisor splits inside the exact table, and test for a level-preserving bipartition of {f_i} + {Y}
(clog P_S + clog P_T == clog F + 1).
  G1ANY  : some minimal factorization has one (closes the pair unconditionally, given Cor2/Cor4/Thm L3)
  SLFAIL : none and the factorization list was NOT truncated (structural lemma fails for every factorization)
  SLCAP  : none found but the list was truncated at CAP (inconclusive)
Guards: DPpin, Ylevel, C1 (enumeration vs DP for n<=NDP), PIN, PF (factorization product), FAC2div/FAC2k
(bookkeeping), F4 (formal level of v == 4), CLV2 (wt(P_S) <= 2^fS whenever fS<=3), F4split,
STOREDIN (the stored flattened tree must appear among the enumerated factorizations unless truncated).
Pre-registered reading: dcr_b3_plan.md.
"""
import math
import random
import sys
import time
from bisect import bisect_right
from collections import Counter
from itertools import combinations

T0 = time.time()
TOTAL = 58.0
ENUM_BUDGET = 28.0
NDP = 3000
LM = 3
KMAX = 60
MAXVALS = 2500000
YS = (14, 42, 74, 82, 98, 134, 146, 194)
CAP = 400
SMALLP = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def wt(n):
    return bin(n).count("1")


def clg(n):
    return (n - 1).bit_length()


def tz(n):
    return (n & -n).bit_length() - 1


def is_prime(n):
    if n < 2:
        return False
    for p in SMALLP:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALLP:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        y = rng.randrange(1, n)
        c = rng.randrange(1, n)
        mm = 128
        g = r = q = 1
        x = ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(mm, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += mm
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if g != n:
            return g


FCACHE = {}


def factorize(n):
    if n in FCACHE:
        return FCACHE[n]
    out = Counter()
    stack = [n]
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        for p in SMALLP:
            while x % p == 0:
                out[p] += 1
                x //= p
        if x == 1:
            continue
        if is_prime(x):
            out[x] += 1
            continue
        d = rho(x)
        stack.append(d)
        stack.append(x // d)
    FCACHE[n] = out
    return out


def divisors(n, gfail):
    f = factorize(n)
    pr = 1
    for p, e in f.items():
        pr *= p ** e
    if pr != n:
        gfail.append(("PF", n))
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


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


def main():
    print("=== dcr_b3: DCR Part B3, all minimal factorizations on stored-tree non-G1C pairs ===", flush=True)
    gfail = []
    c = dp_table(NDP)
    for n, want in ((2, 1), (4, 2), (6, 3), (8, 3), (10, 4), (14, 5)):
        if c[n] != want:
            gfail.append(("DPpin", n, c[n], want))
    for Y in YS:
        if c[Y] - clg(Y) + 1 != 2:
            gfail.append(("Ylevel", Y, c[Y]))
    print(f"DP n<={NDP} built t={time.time()-T0:.1f}s", flush=True)

    # ---- exact level<=3 enumeration (same recurrence as dcr_core.py / dcr_core2.py) ----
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
                if time.time() - T0 > ENUM_BUDGET:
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
    del srt
    print(f"B3 enumeration K_done={kdone} stop={reason} values={len(seen)} t={time.time()-T0:.1f}s", flush=True)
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

    memo = {}
    capped = set()

    def refine(x):
        """All minimal factorizations of x as sorted tuples of non-power-of-2 factors (2-power dropped).
        Exhaustive unless x (or a descendant) lands in `capped`."""
        if x in memo:
            return memo[x]
        if (x & (x - 1)) == 0:
            res = {()}
        else:
            res = {(x,)}
            kx = seen[x]
            for d in divisors(x, gfail):
                if d < 2 or d * d > x:
                    continue
                if time.time() - T0 > TOTAL + 1.0:
                    capped.add(x)  # hard deadline: truncated => inconclusive (SLCAP), never SLFAIL
                    break
                e = x // d
                kd = seen.get(d)
                ke = seen.get(e)
                if kd is None or ke is None or kd + ke != kx:
                    continue
                rd = refine(d)
                re_ = refine(e)
                if d in capped or e in capped:
                    capped.add(x)
                for A_ in rd:
                    for B_ in re_:
                        if len(res) >= CAP:
                            capped.add(x)
                            break
                        res.add(tuple(sorted(A_ + B_)))
        memo[x] = res
        return res

    def g1_split(F, kk, stats, clv):
        nF = len(F)
        Ftot = 1
        for f in F:
            Ftot *= f
        ktot = sum(kk)
        cF = clg(Ftot)
        half = 1 << (nF - 1)
        pS = [1] * half
        kS = [0] * half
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
                    stats["CLV2"] += 1
                    if len(clv) < 6:
                        clv.append((F, P_, f_))
            if clg(PS) + clg(PT) == cF + 1:
                if fS + fT != 4:
                    stats["F4split"] += 1
                return True, mask
        return False, None

    # ---- collect residual pairs first (cheap), then refine with a time check ----
    pairs = []
    for Z, k in seen.items():
        if k - clg(Z) + 1 != 3 or (Z & (Z - 1)) == 0:
            continue
        w = wt(Z)
        cz = clg(Z)
        fz = fac[Z]
        for Y in YS:
            cy = clg(Y)
            if 3 * w - cy + 1 <= 16:
                continue
            W = Y - 2
            Kc = cz + cy
            v = Z * Y
            if not (Z * W <= (1 << (Kc - 1)) < v):
                continue
            if v.bit_length() - tz(v) <= 16:
                continue
            F0 = list(fz) + [Y]
            kk0 = [seen[f] for f in fz] + [c[Y]]
            ok0, _ = g1_split(F0, kk0, Counter(), [])
            if ok0:
                continue
            pairs.append((Z, Y))
    nres = len(pairs)
    print(f"B3 residual pairs res={nres} (expect 7020 = exp 19 HRGD) distinctZ={len({p[0] for p in pairs})} "
          f"t={time.time()-T0:.1f}s", flush=True)
    if nres != 7020:
        print("B3 NOTE RES7020 mismatch: reconcile filter order with exp 19 before reading SLFAIL", flush=True)

    # process smaller Z first (cheaper factorization trees); deterministic order
    pairs.sort()
    stats = Counter()
    tab = Counter()
    clv = []
    slfail_ex = []
    slcap_ex = []
    g1any_ex = []
    nlists_hist = Counter()
    nproc = 0
    timed_out = False
    for Z, Y in pairs:
        if time.time() - T0 > TOTAL:
            timed_out = True
            break
        k = seen[Z]
        w = wt(Z)
        fz = fac[Z]
        pf = 1
        kf = 0
        for f in fz:
            pf *= f
            kf += seen[f]
        key = (Y, w)
        tab[(key, "res")] += 1
        if kf + c[Y] - clg(pf * Y) + 1 != 4:
            gfail.append(("F4", Z, Y))
        lists = refine(Z)
        nlists_hist[min(len(lists), CAP)] += 1
        iscap = Z in capped
        if not iscap and tuple(sorted(fz)) not in lists:
            gfail.append(("STOREDIN", Z, fz))
        found = None
        nontriv = 0
        for lst in lists:
            p = 1
            kl = 0
            for f in lst:
                p *= f
                kl += seen[f]
            if Z % p:
                gfail.append(("FAC2div", Z, lst))
                continue
            p2 = Z // p
            if p2 & (p2 - 1) or kl + p2.bit_length() - 1 != k:
                gfail.append(("FAC2k", Z, lst))
                continue
            nontriv += int(tuple(lst) != tuple(sorted(fz)))
            F = list(lst) + [Y]
            kk = [seen[f] for f in lst] + [c[Y]]
            ok, mask = g1_split(F, kk, stats, clv)
            if ok:
                found = (lst, mask)
                break
        nproc += 1
        if found is not None:
            tab[(key, "G1ANY")] += 1
            if len(g1any_ex) < 10:
                g1any_ex.append((Z, Y, fz, found[0]))
        elif iscap:
            tab[(key, "SLCAP")] += 1
            if len(slcap_ex) < 6:
                slcap_ex.append((Z, Y, len(lists)))
        else:
            tab[(key, "SLFAIL")] += 1
            if len(slfail_ex) < 25:
                v = Z * Y
                eps = math.log2(v) % 1.0
                slfail_ex.append((Z, Y, w, wt(v), len(lists), sorted(lists)[:3], round(eps, 5)))
    print(f"B3 processed {nproc}/{nres} {'TIMEOUT(partial)' if timed_out else 'complete'} "
          f"capped_values={len(capped)} CLV2={stats['CLV2']} {clv[:3]} F4split={stats['F4split']} "
          f"nlists hist {sorted(nlists_hist.items())[:25]} t={time.time()-T0:.1f}s", flush=True)
    print("B3 (Y,wZ): res G1ANY SLFAIL SLCAP")
    keys = sorted({kk_[0] for kk_ in tab})
    totals = Counter()
    for key in keys:
        row = [tab[(key, s)] for s in ("res", "G1ANY", "SLFAIL", "SLCAP")]
        for s, x in zip(("res", "G1ANY", "SLFAIL", "SLCAP"), row):
            totals[s] += x
        print(f"   {key}: {row}")
    print(f"B3 totals(processed) {dict(totals)}")
    print(f"B3 G1ANY examples (Z,Y,stored factors,winning factorization): {g1any_ex}")
    print(f"B3 SLFAIL examples (Z,Y,wZ,wt v,#factorizations,first 3,eps[float]): {slfail_ex}")
    print(f"B3 SLCAP examples (Z,Y,#lists): {slcap_ex}")
    ok = not gfail and stats["CLV2"] == 0 and stats["F4split"] == 0
    print(f"B3 GUARDS {'PASS' if ok else 'FAIL ' + str(gfail[:4]) + ' n=' + str(len(gfail))} K_done={kdone} "
          f"res={nres} processed={nproc} {'PARTIAL' if timed_out else 'COMPLETE'}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except MemoryError:
        print("B3 ERROR MemoryError", flush=True)
    except Exception as e:  # noqa
        print(f"B3 ERROR {type(e).__name__}: {e}", flush=True)
    print(f"DONE t={time.time()-T0:.1f}s. Exact iff GUARDS PASS and COMPLETE. Finite evidence only; "
          "not a proof of AX-IC-0008.", flush=True)
    sys.exit(0)
