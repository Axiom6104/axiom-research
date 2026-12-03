#!/usr/bin/env python3
"""lemma_t_check.py (task 50, Campaign 26). Exact, pure stdlib, always exits 0. Finite evidence only.

Checks Lemma T / Corollary T / Proposition P1 of lemma_T.md on every minimal product split
v = Z*Y of every even v with level(v) <= 4 and ||v|| <= K (default 32).

For each orientation (Z, Y) of a minimal split where Y is sum-topped:
  P1   : if level(Z)=1 and gamma=0 then wt(v) <= 2^(L-1)+4                       [viol P1]
  If moreover Y = W+2 with ||W||+1 = ||Y|| (minimal +2 split):
  T(i) : non-crossing clog(Z*W) = clog(v): ||Z*W|| <= ||v||-1 (lookup)            [viol TNC_lev]
         wt(Z*W) <= 2^(L-1) (instance of H_{<L}; would refute AX-IC-0008)       [viol TNC_H]
         wt(v) <= wt(ZW)+wt(Z)                                                   [viol TNC_sub]
  T(ii): crossing, level(Z)=1, gamma=0, Z=2^a(2^s+1), s>=1, N=clog Y:
         N<=s => Y=2^N                                                           [viol TC_pow]
         else W >= 2^N-2^(N-s) and wt(W) >= s                                   [viol TC_top]
              u=(2^s+1)Y-2^(s+N) even, 0<u<=2^(s+1)+2                            [viol TC_u]
              wt(v)=1+wt(u)                                                      [viol TC_id]
              wt(v) <= 1+max(2,s)                                                [viol TC_bd]
              W > 2^(N-1) => level(W) = L-1                                      [viol TC_levx]
  Cor T: level(Z)=1, gamma=0 => wt(v) <= 2^(L-1)+2                               [viol CT]
Coverage of CORE values (no minimal +, no gamma=1 split, no power-of-2 factor split) by class
  T (some Cor-T split), P1 (some P1 split, no Cor-T split), resid (neither); per (L, only1).

Enumeration = sl_u.py / sl_shape3.py scheme (exp 12/13 receipts GUARDS PASS) with Lm=4.
GUARDS: C1 (DP table n<=3000: exact ||n|| for level<=4 and absence otherwise), C2 (product level
formula), C4 (len(seen) pinned to exp 12/13 receipts at k=4..32), C5 (flags vs DP for n<=3000).
Usage: python lemma_t_check.py [K=32] [budget_s=14] [maxvals=3200000] [memcap_mb=1500]
"""
import sys
import time
from bisect import bisect_right
from collections import Counter

N0 = 3000
KM = 63
LM = 4
PIN = {4: 7, 8: 57, 12: 467, 16: 3648, 20: 21384, 24: 86145, 28: 254909, 32: 611096}
WATCH = {132, 636, 1080, 1212, 11772, 17760240}
VIOL = ("P1", "TNC_lev", "TNC_H", "TNC_sub", "TC_pow", "TC_top", "TC_u", "TC_id", "TC_bd",
        "TC_levx", "TC_C7", "CT")

try:
    (5).bit_count()

    def pc(n):
        return n.bit_count()
except AttributeError:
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


def upd(mx, key, val, wit):
    o = mx.get(key)
    if o is None or val > o[0] or (val == o[0] and wit < o[1]):
        mx[key] = (val, wit)


def run(K, budget, maxvals, c):
    Lm = LM
    t0 = time.time()
    seen = {2: 1}
    srt = [None, [2]]
    keepflags = {2: 0}
    c5bad, c5done, c4bad = [], set(), []
    G = Counter()       # (name, L) -> count (violations and statistics)
    GW = {}             # name -> witnesses (<=4)
    MX = {}             # key -> (max, smallest witness)
    cov = Counter()
    covmx = {}
    resid4 = []         # (wt, v, pattern) of level-4 residual core values
    watch = {}
    st = {"c2": 0, "done": 1}
    print(f"=== PHASE Lm={Lm} K={K} budget={budget}s ===", flush=True)

    def stage(k):
        lo = (1 << (k - Lm)) if k > Lm else 0
        fl, cb = {}, {}
        loc, locw, locmx, locwatch = Counter(), {}, {}, []
        lc2 = 0

        def bad(name, L, w):
            loc[(name, L)] += 1
            lst = locw.setdefault(name, [])
            if len(lst) < 4:
                lst.append(w)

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
                        X = x if x >= y else y
                        d = clg(v) - clg(X)
                        if d != 0 and d != 1:
                            lc2 += 1
        for a in range(1, k // 2 + 1):
            ys = srt[k - a]
            for x in srt[a]:
                if time.time() - t0 > budget:
                    return None, "time"
                j = bisect_right(ys, lo // x)
                cx = clg(x)
                lx = a - cx + 1
                xpow = x & (x - 1) == 0
                for i in range(j, len(ys)):
                    y = ys[i]
                    v = x * y
                    if v in seen:
                        continue
                    cy = clg(y)
                    cv = clg(v)
                    g = cx + cy - cv
                    ly = k - a - cy + 1
                    L = k - cv + 1
                    if g not in (0, 1) or L != lx + ly - 1 + g:
                        lc2 += 1
                    if g == 1:
                        bits = 2
                    elif xpow or y & (y - 1) == 0:
                        bits = 4
                    else:
                        m = lx if lx < ly else ly
                        bits = 8 | (1 << (m + 4))
                    fl[v] = fl.get(v, 0) | bits
                    # ---- Lemma T / P1 checks on both orientations ----
                    for (Z, Y, lZ, cZ, cY) in ((x, y, lx, cx, cy), (y, x, ly, cy, cx)):
                        sY = seen[Y]
                        if not (sY >> 6) & 1:
                            continue
                        p1 = lZ == 1 and g == 0
                        wv = pc(v)
                        hb = 1 << (L - 1)
                        if p1:
                            cb[v] = cb.get(v, 0) | 1
                            upd(locmx, ("P1", L), wv, v)
                            if wv > hb + 4:
                                bad("P1", L, (v, Z, Y))
                        Wv = Y - 2
                        if Wv < 2:
                            continue
                        sW = seen.get(Wv)
                        if sW is None or (sW & KM) + 1 != (sY & KM):
                            continue
                        ZW = Z * Wv
                        if clg(ZW) == cv:
                            loc[("nc", L)] += 1
                            sZW = seen.get(ZW)
                            if sZW is None or (sZW & KM) > k - 1:
                                bad("TNC_lev", L, (v, Z, Y))
                            wzw = pc(ZW)
                            if wzw > hb:
                                bad("TNC_H", L, (v, Z, Y, ZW))
                            if wv > wzw + pc(Z):
                                bad("TNC_sub", L, (v, Z, Y))
                            upd(locmx, ("nc-excess", L, int(p1)), wv - hb, v)
                            case = "nc"
                            info = (ZW, wzw)
                        else:
                            loc[("cr", L)] += 1
                            case = "cr"
                            info = None
                            if p1 and not Z & (Z - 1) == 0:
                                a2 = (Z & -Z).bit_length() - 1
                                Zo = Z >> a2
                                s = (Zo - 1).bit_length() - 1
                                if Zo != (1 << s) + 1:
                                    bad("TC_C7", L, (v, Z, Y))
                                N = cY
                                if N <= s:
                                    loc[("cr_pow", L)] += 1
                                    if Y != 1 << N:
                                        bad("TC_pow", L, (v, Z, Y))
                                else:
                                    if Wv < (1 << N) - (1 << (N - s)) or pc(Wv) < s:
                                        bad("TC_top", L, (v, Z, Y))
                                    u = Zo * Y - (1 << (s + N))
                                    info = (s, u)
                                    if not (0 < u <= (1 << (s + 1)) + 2) or u & 1:
                                        bad("TC_u", L, (v, Z, Y, u))
                                    elif wv != 1 + pc(u):
                                        bad("TC_id", L, (v, Z, Y, u))
                                    if wv > 1 + max(2, s):
                                        bad("TC_bd", L, (v, Z, Y, s))
                                    if Wv > (1 << (N - 1)) and (sW & KM) - N + 1 != L - 1:
                                        bad("TC_levx", L, (v, Z, Y))
                                upd(locmx, ("cr-wt", L), wv, v)
                            elif not p1:
                                loc[("cr_other", L)] += 1
                        if p1:
                            cb[v] = cb.get(v, 0) | 2
                            upd(locmx, ("T", L), wv, v)
                            if wv > hb + 2:
                                bad("CT", L, (v, Z, Y))
                        if v in WATCH:
                            locwatch.append((v, Z, Y, Wv, case, info, int(p1)))
        if len(seen) + len(fl) > maxvals:
            return None, "size"
        return (fl, cb, loc, locw, locmx, locwatch, lc2), None

    def summary(kd):
        bad = []
        for n in range(2, N0 + 1, 2):
            if c[n] > kd:
                continue
            inlev = c[n] - (clg(n) - 1) <= Lm
            got = seen.get(n)
            if inlev and (got is None or got & KM != c[n]):
                bad.append(n)
            if (not inlev) and got is not None:
                bad.append(n)
        for n, f in keepflags.items():
            if n not in c5done:
                c5done.add(n)
                if dp_flags(c, n) != f:
                    c5bad.append(n)
        ok = not bad and st["c2"] == 0 and not c5bad and not c4bad
        nv = {nm: sum(G[(nm, L)] for L in range(1, Lm + 1)) for nm in VIOL}
        mok = all(nv[nm] == 0 for nm in VIOL)
        print(f"--- SUMMARY Lm={Lm} K_done={kd} t={time.time()-t0:.1f}s values={len(seen)}")
        print(f"C1 {'PASS' if not bad else 'FAIL'} {bad[:5]} C2={st['c2']} C4={'ok' if not c4bad else c4bad[:3]} "
              f"C5={len(c5bad)} {c5bad[:3]} GUARDS {'PASS' if ok else 'FAIL'} at K_done={kd}")
        print("LEMMA-T/P1 violations: " + " ".join(f"{nm}={nv[nm]}" for nm in VIOL)
              + f" -> MATH {'PASS' if mok else 'FAIL'}")
        for nm in VIOL:
            if nv[nm]:
                print(f"  {nm} witnesses: {GW.get(nm, [])[:4]}")
        for L in range(2, Lm + 1):
            print(f"L={L}: splits nc={G[('nc', L)]} cr={G[('cr', L)]} (cr with y=2^N: {G[('cr_pow', L)]}, "
                  f"cr not level-1/gamma0: {G[('cr_other', L)]}) | max wt: T={MX.get(('T', L))} "
                  f"P1={MX.get(('P1', L))} cr={MX.get(('cr-wt', L))} | max wt-2^(L-1) nc: "
                  f"p1={MX.get(('nc-excess', L, 1))} any-Z={MX.get(('nc-excess', L, 0))} "
                  f"| bounds: CorT {(1 << (L-1)) + 2}, P1 {(1 << (L-1)) + 4}")
        print("CORE coverage (L, only1, class): count, (max wt, witness)")
        for key in sorted(cov):
            print(f"  {key}: {cov[key]} {covmx[key]}")
        top = sorted(resid4, reverse=True)[:8]
        print(f"level-4 residual core (no P1 split), top by wt: {top}")
        for v in sorted(watch):
            print(f"  watch v={v} wt={pc(v)} ||v||={seen[v] & KM} [(Z,Y,W,case,info,p1)]: "
                  f"{sorted(set(map(str, watch[v])))[:6]}")
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        fl, cb, loc, locw, locmx, locwatch, lc2 = res
        try:
            new = sorted(fl)
            for v in new:
                seen[v] = k | (fl[v] << 6)
            srt.append(new)
            st["c2"] += lc2
            G.update(loc)
            for nm, lst in locw.items():
                g0 = GW.setdefault(nm, [])
                g0.extend(lst[: max(0, 4 - len(g0))])
            for key, (val, wit) in locmx.items():
                upd(MX, key, val, wit)
            for t in locwatch:
                watch.setdefault(t[0], []).append(t[1:])
            for v in new:
                f = fl[v]
                L = k - clg(v) + 1
                if v <= N0:
                    keepflags[v] = f
                if f & 7:
                    continue
                pat = tuple(m for m in range(1, Lm + 1) if f >> (m + 4) & 1)
                bcv = cb.get(v, 0)
                cl = "T" if bcv & 2 else ("P1" if bcv & 1 else "resid")
                key = (L, pat == (1,), cl)
                cov[key] += 1
                upd(covmx, key, pc(v), v)
                if cl == "resid" and L == 4:
                    resid4.append((pc(v), v, pat))
                    if len(resid4) > 64:
                        resid4.sort(reverse=True)
                        del resid4[16:]
            if k in PIN and len(seen) != PIN[k]:
                c4bad.append((k, len(seen), PIN[k]))
            del fl, res, cb
            st["done"] = k
        except MemoryError:
            print(f"GUARD: MemoryError committing k={k}; use last periodic SUMMARY", flush=True)
            break
        if k % 4 == 0:
            print(f"k={k} tot={len(seen)} new={len(new)} t={time.time()-t0:.1f}s", flush=True)
        if k % 4 == 0 and k >= 16 and k != K:
            summary(k)
    summary(st["done"])
    print(f"END PHASE Lm={Lm} K_done={st['done']}", flush=True)


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    K = min(K, 36)
    bud = min(float(sys.argv[2]) if len(sys.argv) > 2 else 14.0, 18.0)
    maxvals = int(sys.argv[3]) if len(sys.argv) > 3 else 3_200_000
    memcap_mb = int(sys.argv[4]) if len(sys.argv) > 4 else 1500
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
    try:
        run(K, bud, maxvals, c)
    except MemoryError:
        print("GUARD: MemoryError in phase; use its last SUMMARY", flush=True)
    print("DONE. Exact iff final GUARDS PASS. Finite evidence only; does not prove AX-IC-0008.", flush=True)


if __name__ == "__main__":
    main()
