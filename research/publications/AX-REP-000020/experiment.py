#!/usr/bin/env python3
"""d_class_check.py (task 51, Campaign 26). Exact, pure stdlib, always exits 0. Finite evidence only.

Checks lemma_D.md (Lemma D, Lemma SP, crossing identity CI; plus Cor T / P1 re-checks) on every
minimal 2-factor product split v = Z*Y of every even v with level(v) <= 4 and ||v|| <= K, and
classifies every CORE value (no minimal + root, no gamma=1 split, no power-of-2 factor split) by the
first proved route available:
  T   : level Z = 1, gamma=0, Y = W+2 minimal (||W||+1=||Y||)        bound 2^(L-1)+2   [viol CT]
  D   : Y = W+2 minimal, clog(Z*W) = clog v, level Z <= L-1          bound 2^(L-1)+2^lZ
        sub-checks: Z*W found with ||ZW||<=k-1 [D_lev], wt(ZW)<=2^(L-1) [D_H],
                    wt(Z)<=2^lZ [D_HZ], wt(v)<=2^(L-1)+2^lZ [D_bd]
  SP  : Y sum-topped, level Y >= 2, level Z <= L-1, no delta=0 minimal +2 split of Y
        checks wt(Y) <= 2^(lY-1) [SP_Y], wt(v) <= 2^(lZ+lY-1) [SP_bd]
  P1  : level Z = 1, gamma=0, Y sum-topped (L>=3)                    bound 2^(L-1)+4   [viol P1]
  DC  : Y = W+2 minimal, crossing (clog ZW < clog v), level Z >= 2   OPEN
  none: none of the above.
CI (every crossing minimal +2 split, Z = 2^a*o, o>1 odd, clog v >= clog Z + 2, j = clog v-2-a):
        Y == 2*ceil(2^j/o) and wt(v) == 1 + wt((-2^j) mod o)                       [viol CI]
Enumeration = lemma_t_check.py scheme (exp 14 receipt GUARDS PASS, Lm=4, K=32).
GUARDS: C1 (DP n<=3000 exact ||n|| for level<=4, absence otherwise), C2 (product level formula),
C4 (len(seen) pinned at k=4..36), C5 (split flags vs DP for n<=3000).
Usage: python d_class_check.py [K=36] [budget_s=20] [maxvals=3200000] [memcap_mb=1500]
If the budget guard fires, use the last periodic SUMMARY (printed at k = 16, 20, ..., K-4).
"""
import sys
import time
from bisect import bisect_right
from collections import Counter

N0 = 3000
KM = 63
LM = 4
PIN = {4: 7, 8: 57, 12: 467, 16: 3648, 20: 21384, 24: 86145, 28: 254909, 32: 611096,
       36: 1269984}
WATCH = {9720, 6076, 11772, 38900, 155640, 1049588, 17760240, 284102640}
VIOL = ("CT", "P1", "D_lev", "D_H", "D_HZ", "D_bd", "SP_Y", "SP_bd", "CI")
CLS = ("T", "D", "SP", "P1", "DC", "none")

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
    G = Counter()
    GW = {}
    MX = {}
    cov = Counter()
    covmx = {}
    resid = {"DC": [], "none": []}   # level-4 (wt, v, detail)
    dchist = Counter()               # (L, wt(v) - 2^(L-1)) over DC-only core values
    dclz = Counter()                 # (L, lZ of stored DC split) over DC-only core values
    watch = {}
    st = {"c2": 0, "done": 1}
    print(f"=== PHASE Lm={Lm} K={K} budget={budget}s ===", flush=True)

    def stage(k):
        lo = (1 << (k - Lm)) if k > Lm else 0
        fl, cb, dcd = {}, {}, {}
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
                j0 = bisect_right(ys, lo // x)
                cx = clg(x)
                lx = a - cx + 1
                xpow = x & (x - 1) == 0
                for i in range(j0, len(ys)):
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
                    wv = pc(v)
                    hb = 1 << (L - 1)
                    for (Z, Y, lZ, cZ, cY, lY) in ((x, y, lx, cx, cy, ly), (y, x, ly, cy, cx, lx)):
                        sY = seen[Y]
                        if not (sY >> 6) & 1:
                            continue
                        zpow = Z & (Z - 1) == 0
                        Wv = Y - 2
                        sW = seen.get(Wv) if Wv >= 2 else None
                        plus2 = sW is not None and (sW & KM) + 1 == (sY & KM)
                        d2 = plus2 and clg(Wv) == cY
                        cls = 0
                        if lZ == 1 and g == 0:
                            if L >= 3:
                                cls |= 8
                            upd(locmx, ("P1", L), wv, v)
                            if L >= 3 and wv > hb + 4:
                                bad("P1", L, (v, Z, Y))
                            if plus2:
                                cls |= 1
                                upd(locmx, ("T", L), wv, v)
                                if wv > hb + 2:
                                    bad("CT", L, (v, Z, Y))
                        if lY >= 2 and lZ <= L - 1 and not d2:
                            cls |= 4
                            upd(locmx, ("SP", L), wv, v)
                            if pc(Y) > (1 << (lY - 1)):
                                bad("SP_Y", L, (v, Z, Y))
                            if wv > (1 << (lZ + lY - 1)):
                                bad("SP_bd", L, (v, Z, Y))
                        if plus2:
                            ZW = Z * Wv
                            if clg(ZW) == cv:
                                if lZ <= L - 1:
                                    cls |= 2
                                    upd(locmx, ("D", L, lZ), wv, v)
                                    sZW = seen.get(ZW)
                                    if sZW is None or (sZW & KM) > k - 1:
                                        bad("D_lev", L, (v, Z, Y))
                                    if pc(ZW) > hb:
                                        bad("D_H", L, (v, Z, Y, ZW))
                                    if pc(Z) > (1 << lZ):
                                        bad("D_HZ", L, (v, Z, Y))
                                    if wv > hb + (1 << lZ):
                                        bad("D_bd", L, (v, Z, Y))
                                if v in WATCH:
                                    locwatch.append((v, Z, Y, "nc", lZ, lY, pc(ZW)))
                            else:
                                det = None
                                if not zpow and cv >= cZ + 2:
                                    a2 = (Z & -Z).bit_length() - 1
                                    o = Z >> a2
                                    jj = cv - 2 - a2
                                    r = (-(1 << jj)) % o
                                    if Y != 2 * ((1 << jj) // o + 1) or wv != 1 + pc(r):
                                        bad("CI", L, (v, Z, Y, o, jj, r))
                                    lW = (sW & KM) - clg(Wv) + 1
                                    det = (Z, Y, lZ, lY, o, jj, r, pc(r), pc(Z), pc(Wv), lW)
                                    upd(locmx, ("cr", L, lZ), wv, v)
                                if lZ >= 2:
                                    cls |= 16
                                    if v not in dcd and det is not None:
                                        dcd[v] = det
                                if v in WATCH:
                                    locwatch.append((v, Z, Y, "cr", lZ, lY, det))
                        if cls:
                            cb[v] = cb.get(v, 0) | cls
        if len(seen) + len(fl) > maxvals:
            return None, "size"
        return (fl, cb, dcd, loc, locw, locmx, locwatch, lc2), None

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
        print("D/SP/CI violations: " + " ".join(f"{nm}={nv[nm]}" for nm in VIOL)
              + f" -> MATH {'PASS' if mok else 'FAIL'}")
        for nm in VIOL:
            if nv[nm]:
                print(f"  {nm} witnesses: {GW.get(nm, [])[:4]}")
        print("max wt per route key: " + " ".join(f"{k_}={MX[k_]}" for k_ in sorted(MX, key=str)))
        print("CORE class (L, class): count, (max wt, smallest witness)")
        for L in range(2, Lm + 1):
            row = [f"{cl}={cov[(L, cl)]}{covmx.get((L, cl), '')}" for cl in CLS]
            print(f"  L={L}: " + " ".join(row))
        print(f"  DC-only hist (L, wt-2^(L-1)): {sorted(dchist.items())}")
        print(f"  DC-only lZ hist (L, lZ): {sorted(dclz.items())}")
        for nm in ("DC", "none"):
            top = sorted(resid[nm], reverse=True)[:8]
            print(f"  L=4 {nm}-only top [(wt, v, (Z,Y,lZ,lY,o,j,r,wt r,wt Z,wt W,lev W) | pattern)]: {top}")
        for v in sorted(watch):
            print(f"  watch v={v} wt={pc(v)} ||v||={seen[v] & KM}: {sorted(set(map(str, watch[v])))[:6]}")
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        fl, cb, dcd, loc, locw, locmx, locwatch, lc2 = res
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
                bcv = cb.get(v, 0)
                if bcv & 1:
                    cl = "T"
                elif bcv & 2:
                    cl = "D"
                elif bcv & 4:
                    cl = "SP"
                elif bcv & 8:
                    cl = "P1"
                elif bcv & 16:
                    cl = "DC"
                else:
                    cl = "none"
                cov[(L, cl)] += 1
                wv = pc(v)
                upd(covmx, (L, cl), wv, v)
                if cl == "DC":
                    dchist[(L, wv - (1 << (L - 1)))] += 1
                    det = dcd.get(v)
                    if det is not None:
                        dclz[(L, det[2])] += 1
                if L == 4 and cl in resid:
                    pat = tuple(m for m in range(1, Lm + 1) if f >> (m + 4) & 1)
                    lst = resid[cl]
                    lst.append((wv, v, dcd.get(v) if cl == "DC" else pat))
                    if len(lst) > 64:
                        lst.sort(reverse=True)
                        del lst[16:]
            if k in PIN and len(seen) != PIN[k]:
                c4bad.append((k, len(seen), PIN[k]))
            del fl, res, cb, dcd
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
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    K = min(K, 36)
    bud = min(float(sys.argv[2]) if len(sys.argv) > 2 else 20.0, 24.0)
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
