#!/usr/bin/env python3
"""sl_check.py (task 45, Campaign 26). Exact, pure Python stdlib, always exits 0.

Finite test of lemma_SL_general.md:
  Lemma S_L (sum-topped level-L values: wt <= 2^(L-1)+1, with sub-bounds (b),(c),(d) and the
  shape claim) and Corollary R (a least counterexample to AX-IC-0008 must be "core": no minimal
  sum split, every minimal product split has g=0 and no power-of-2 factor).
Finite evidence only; not a proof.

Method: level-limited exact enumeration by leaf count k (as in level4_probe_v2.py). Stage k
  produces exactly the values with ||v|| = k and level <= Lm. Every minimal split of such a value
  has both parts of level <= Lm, and the smaller-complexity summand has ||.|| <= Lm, so all minimal
  splits are generated. Checks are done ON THE FLY for every minimal split of every new value
  (v new at stage k  <=>  ||v|| = k), so nothing per split is stored.
Phases: one independent run per Lm in PHASES (default 6,5), each with budget_s/len(PHASES).
Output is kept short (receipt cap): stage lines every 4 k, compact guard lines every 4 k from 16,
full table only in each phase's final SUMMARY. Violation lists keep <= 20 per stage (counts are
therefore lower bounds when nonzero; expected 0).

Exactness guards (per summary):
  C1  DP cross-check of ||n|| for all even n <= N0 with ||n|| <= K_done (both directions).
  C2  identities: sum L = lev(x)+b-delta, delta in {0,1}; product L = lx+ly-1+g, g in {0,1}.
  C4  #(level<=4, ||v||<=k) equals the level4 v1/v2 receipt totals (independent anchor).
  C5  for v <= N0: the stored split flags (sum / good / pow / g0-nonpow + pattern bits) equal those
      recomputed from the DP table.
  GUARD  an interrupted stage (time, size, MemoryError) is discarded entirely (stage-local stats).
PASS iff C1 PASS, C2=0, C4 ok, C5=0.
Lemma counters (expected 0): VB VC VD VE VS VSH (see lemma), AXv = wt > 2^level.
Usage: python sl_check.py [PHASES=6,5] [K=40] [budget_s=50] [maxvals=3000000] [memcap_mb=1500]
"""
import sys
import time
from bisect import bisect_right
from collections import Counter

N0 = 3000
V1_TOTALS = {4: 7, 8: 57, 12: 467, 16: 3648, 20: 21384, 24: 86145,
             28: 254909, 32: 611096, 36: 1269984}

try:
    (5).bit_count()

    def pc(n):
        return n.bit_count()
except AttributeError:  # Python < 3.10
    def pc(n):
        return bin(n).count("1")


def clg(n):
    return (n - 1).bit_length()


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


def dp_flags(c, n):
    """Flags of n from the DP table, same encoding as the enumerator."""
    f = 0
    if any(c[a] + c[n - a] == c[n] for a in range(2, n // 2 + 1, 2)):
        f |= 1
    d = 2
    while d * d <= n:
        e = n // d
        if n % d == 0 and e % 2 == 0 and c[d] + c[e] == c[n]:
            cx, cy, cv = clg(d), clg(e), clg(n)
            g = cx + cy - cv
            if g == 1:
                f |= 2
            elif d & (d - 1) == 0 or e & (e - 1) == 0:
                f |= 4
            else:
                lx, ly = c[d] - cx + 1, c[e] - cy + 1
                f |= 8 | (1 << (min(lx, ly) + 4))
        d += 2
    return f


def run_phase(Lm, K, budget, maxvals, c):
    t0 = time.time()
    seen = {2: 1}
    srt = [None, [2]]
    keepflags = {2: 0}
    done = 1
    cnt4 = 1  # values with level <= 4 (2 has level 1)
    G = {"c2": 0, "c4": []}
    LV = ("VB", "VC", "VD", "VE", "VS", "VSH")
    viol = {x: [] for x in LV}
    axv = []
    lcnt, lmax = Counter(), Counter()
    scnt, smax, stight = Counter(), Counter(), Counter()
    ccnt, cmax, chalf = Counter(), Counter(), Counter()
    cwit = {}
    cpat = Counter()
    casemax = {}
    casecnt = Counter()
    print(f"=== PHASE Lm={Lm} K={K} budget={budget}s ===", flush=True)

    def stage(k):
        lo = (1 << (k - Lm)) if k > Lm else 0
        fl = {}
        loc = {x: [] for x in LV}
        lc2 = 0
        lcm = {}
        lcc = Counter()
        for b in range(1, min(Lm, k - 1) + 1):
            if b > k - b:
                break
            xsl = srt[k - b]
            for y in srt[b]:
                if time.time() - t0 > budget:
                    return None, "time"
                for x in xsl:
                    v = x + y
                    if v > lo and v not in seen:
                        fl[v] = fl.get(v, 0) | 1
                        if x >= y:
                            X, Y, bY = x, y, b
                        else:
                            X, Y, bY = y, x, k - b
                        Mv = (v - 1).bit_length() - 1
                        MX = (X - 1).bit_length() - 1
                        d = Mv - MX
                        Lv = k - Mv
                        aX = seen[X] - MX
                        if d not in (0, 1) or Lv != aX + bY - d or seen[X] + bY != k:
                            lc2 += 1
                            continue
                        w = pc(v)
                        if d == 1:
                            case = "B"
                            MY = (Y - 1).bit_length() - 1
                            if w > 1 + (MY if MY > 1 else 1) or w > max(2, Lv):
                                loc["VB"].append((v, X, Y))
                        elif bY >= 2:
                            case = "C"
                            if Lv - bY < 1 or w > (1 << (Lv - bY)) + (1 << (bY - 1)) \
                                    or w > (1 << (Lv - 2)) + 2:
                                loc["VC"].append((v, X, Y))
                        else:
                            case = "D"
                            if Y != 2 or aX != Lv - 1 or w > pc(X) + 1:
                                loc["VD"].append((v, X, Y))
                            if w == (1 << (Lv - 1)) + 1 and (pc(X) != (1 << (Lv - 1)) or X & 3):
                                loc["VE"].append((v, X, Y))
                        if w > (1 << (Lv - 1)) + 1:
                            loc["VS"].append((v, X, Y))
                        thr = max(Lv, (1 << (Lv - 2)) + 2 if Lv >= 2 else 2)
                        if w > thr and not (d == 0 and Y == 2):
                            loc["VSH"].append((v, X, Y))
                        kk = (Lv, case)
                        lcc[kk] += 1
                        if w > lcm.get(kk, (0,))[0]:
                            lcm[kk] = (w, v, X, Y)
        for a in range(1, k // 2 + 1):
            ys = srt[k - a]
            for x in srt[a]:
                if time.time() - t0 > budget:
                    return None, "time"
                j = bisect_right(ys, lo // x)
                cx = (x - 1).bit_length()
                lx = a - cx + 1
                xpow = x & (x - 1) == 0
                for i in range(j, len(ys)):
                    y = ys[i]
                    v = x * y
                    if v not in seen:
                        cy = (y - 1).bit_length()
                        cv = (v - 1).bit_length()
                        g = cx + cy - cv
                        ly = k - a - cy + 1
                        if g not in (0, 1) or k - cv + 1 != lx + ly - 1 + g:
                            lc2 += 1
                        if g == 1:
                            bits = 2
                        elif xpow or y & (y - 1) == 0:
                            bits = 4
                        else:
                            bits = 8 | (1 << ((lx if lx < ly else ly) + 4))
                        fl[v] = fl.get(v, 0) | bits
        if len(seen) + len(fl) > maxvals:
            return None, "size"
        return (fl, loc, lc2, lcm, lcc), None

    def summary(kd, detail):
        bad = []
        for n in range(2, N0 + 1, 2):
            if c[n] > kd:
                continue
            inlev = c[n] - (clg(n) - 1) <= Lm
            if inlev and seen.get(n) != c[n]:
                bad.append(n)
            if (not inlev) and n in seen:
                bad.append(n)
        c5 = [n for n, f in keepflags.items() if dp_flags(c, n) != f]
        ok = (not bad) and G["c2"] == 0 and not G["c4"] and not c5
        print(f"--- SUMMARY Lm={Lm} K_done={kd} t={time.time()-t0:.1f}s values={len(seen)}")
        print(f"C1 {'PASS' if not bad else 'FAIL'} {bad[:5]} C2={G['c2']} C4={G['c4'] or 'ok'} "
              f"C5={len(c5)} {c5[:5]} GUARDS {'PASS' if ok else 'FAIL'} at K_done={kd}")
        print("lemma viol: " + " ".join(f"{x}={len(viol[x])}" for x in LV)
              + f" AXv={len(axv)} {axv[:3]}")
        if not detail:
            sys.stdout.flush()
            return
        for x in LV:
            if viol[x]:
                print(f"  {x} first: {viol[x][:3]}")
        print("L: n maxwt | sumtop n max tight(=2^(L-1)+1) | core n max n(wt>2^(L-1))")
        for L in range(1, Lm + 1):
            print(f" {L}: {lcnt[L]} {lmax[L]} | {scnt[L]} {smax[L]} {stight[L]} | "
                  f"{ccnt[L]} {cmax[L]} {chalf[L]}")
        if detail:
            print("sum-split case max (L,case): count, (wt, v, X, Y):")
            for kk in sorted(casemax):
                print(f"  {kk}: {casecnt[kk]} {casemax[kk]}")
            print("core pattern sets (L, min-level set of g0 splits): count")
            for kk, n_ in sorted(cpat.items()):
                print(f"  {kk}: {n_}")
            print("core max witnesses (L: wt, v, oddpart):")
            for L in sorted(cwit):
                print(f"  {L}: {cwit[L]}")
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        fl, loc, lc2, lcm, lcc = res
        try:
            new = sorted(fl)
            for v in new:
                seen[v] = k
            srt.append(new)
            G["c2"] += lc2
            for x in LV:
                viol[x].extend(loc[x][:20])
            for kk, val in lcm.items():
                if val[0] > casemax.get(kk, (0,))[0]:
                    casemax[kk] = val
            casecnt.update(lcc)
            for v in new:
                f = fl[v]
                cv = (v - 1).bit_length()
                L = k - cv + 1
                w = pc(v)
                if L <= 4:
                    cnt4 += 1
                lcnt[L] += 1
                if w > lmax[L]:
                    lmax[L] = w
                if w > (1 << L):
                    axv.append((L, w, v))
                if f & 1:
                    scnt[L] += 1
                    if w > smax[L]:
                        smax[L] = w
                    if w == (1 << (L - 1)) + 1:
                        stight[L] += 1
                if f & 7 == 0:
                    ccnt[L] += 1
                    if w > cmax[L]:
                        cmax[L] = w
                        cwit[L] = (w, v, v >> ((v & -v).bit_length() - 1))
                    if w > (1 << (L - 1)):
                        chalf[L] += 1
                    pat = tuple(m for m in range(1, Lm + 1) if f >> (m + 4) & 1)
                    cpat[(L, pat)] += 1
                if v <= N0:
                    keepflags[v] = f
            if k in V1_TOTALS and V1_TOTALS[k] != cnt4:
                G["c4"].append((k, cnt4, V1_TOTALS[k]))
            del fl, res, loc
            done = k
        except MemoryError:
            print(f"GUARD: MemoryError committing k={k}; use last periodic SUMMARY", flush=True)
            break
        if k % 4 == 0:
            print(f"k={k} tot={len(seen)} new={len(new)} t={time.time()-t0:.1f}s", flush=True)
        if k % 4 == 0 and k >= 16 and k != K:
            summary(k, detail=False)
    summary(done, detail=True)
    print(f"END PHASE Lm={Lm} K_done={done}", flush=True)
    seen.clear()
    srt.clear()


def main():
    phases = [int(p) for p in (sys.argv[1] if len(sys.argv) > 1 else "6,5").split(",")]
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    budget = float(sys.argv[3]) if len(sys.argv) > 3 else 50.0
    maxvals = int(sys.argv[4]) if len(sys.argv) > 4 else 3_000_000
    memcap_mb = int(sys.argv[5]) if len(sys.argv) > 5 else 1500
    try:
        import resource
        cap = memcap_mb * 1024 * 1024
        soft, hardlim = resource.getrlimit(resource.RLIMIT_AS)
        if hardlim == resource.RLIM_INFINITY or hardlim > cap:
            resource.setrlimit(resource.RLIMIT_AS, (cap, hardlim))
            print(f"memcap RLIMIT_AS soft={memcap_mb}MB", flush=True)
    except Exception as e:  # noqa: BLE001
        print(f"memcap not set: {e!r}", flush=True)
    t0 = time.time()
    c = dp_table(N0)
    print(f"DP n<={N0} built t={time.time()-t0:.1f}s", flush=True)
    for Lm in phases:
        try:
            run_phase(Lm, K, budget / len(phases), maxvals, c)
        except MemoryError:
            print(f"GUARD: MemoryError in phase Lm={Lm}; use its last SUMMARY", flush=True)
    print("DONE. Per phase: PASS iff its final GUARDS PASS. Finite evidence only.", flush=True)


if __name__ == "__main__":
    main()
