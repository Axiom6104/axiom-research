#!/usr/bin/env python3
"""dc_detail.py (task 52, Campaign 26). Exact, pure stdlib, always exits 0. Finite evidence only.

Refines d_class_check.py (exp 15) by splitting its "DC" core class (see dc_analysis.md):
  DCC : genuine crossing +2 split, 2 <= lZ <= L-1, closed by Lemma DCC (clog Y >= 2^lZ + 1)
  DCR : genuine crossing +2 split(s), 2 <= lZ <= L-1, none closed (small Y)
  DC4 : only lZ == L crossing +2 splits (Y = 2^s+2 level 1; all-level-1-atom / Gamma family)
Proof checks on every genuine crossing +2 split (gamma=0, Z not pow2, clog Y >= 3):
  DCC : wt(v) <= wt(ZW) + wt(Z) - clog(Y) + 1             (Lemma DCC, hand proof)
  DCL : clog(ZW) == clog(v)-1, ZW enumerated with ||ZW|| <= k-1, level(ZW) <= L
  HZW : wt(ZW) <= 2^L  (H in range; nonzero would be an AX-IC-0008 counterexample)
Re-checks CT, P1, D_bd, SP_bd from d_class_check. Reproduction: DCC+DCR+DC4 at L=4 must equal the
old DC counts {24:17, 28:47, 32:70} [REPRO], and 'none' must be 0 at L >= 3.
GUARDS: C1 (DP n<=3000 exact ||n|| for level<=4), C2 (product level formula), C4 (pinned counts),
C5 (split flags vs DP for n<=3000). Exact iff GUARDS PASS.
Usage: python dc_detail.py [K=36] [budget_s=20] [maxvals=3200000] [memcap_mb=1500]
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
OLD_DC4 = {24: 17, 28: 47, 32: 70}
VIOL = ("CT", "P1", "D_bd", "SP_bd", "DCC", "DCL", "HZW")
CLS = ("T", "D", "SP", "P1", "DCC", "DCR", "DC4", "none")

try:
    (5).bit_count()

    def pc(n):
        return n.bit_count()
except AttributeError:
    def pc(n):
        return bin(n).count("1")


def clg(n):
    return (n - 1).bit_length()


def oddfac(n):
    while n % 2 == 0:
        n //= 2
    f, p = [], 3
    while p * p <= n and p < 400000:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 2
    if n > 1:
        f.append(n)
    return f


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
    resid = {"DCR": [], "DC4": [], "DCC": []}
    dcrY = Counter()          # (L, Y) over genuine unclosed splits of DCR-only values
    dcrYmx = {}               # (L, Y) -> (max wt v, witness)
    dcslack = Counter()       # (L, lZ, bound - wt) min over closed DCC split, per DCC-only value
    st = {"c2": 0, "done": 1}
    print(f"=== PHASE Lm={Lm} K={K} budget={budget}s ===", flush=True)

    def stage(k):
        lo = (1 << (k - Lm)) if k > Lm else 0
        fl, cb, det = {}, {}, {}
        loc, locw, locmx = Counter(), {}, {}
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
                    if g != 0 or bits & 4:
                        continue          # only gamma=0, no-power-factor splits matter for core
                    wv = pc(v)
                    hb = 1 << (L - 1)
                    for (Z, Y, lZ, cZ, cY, lY) in ((x, y, lx, cx, cy, ly), (y, x, ly, cy, cx, lx)):
                        sY = seen[Y]
                        if not (sY >> 6) & 1:
                            continue
                        Wv = Y - 2
                        sW = seen.get(Wv) if Wv >= 2 else None
                        plus2 = sW is not None and (sW & KM) + 1 == (sY & KM)
                        d2 = plus2 and clg(Wv) == cY
                        cls = 0
                        if lZ == 1:
                            if L >= 3:
                                cls |= 8
                                if wv > hb + 4:
                                    bad("P1", L, (v, Z, Y))
                            if plus2:
                                cls |= 1
                                if wv > hb + 2:
                                    bad("CT", L, (v, Z, Y))
                        if lY >= 2 and lZ <= L - 1 and not d2:
                            cls |= 4
                            if wv > (1 << (lZ + lY - 1)):
                                bad("SP_bd", L, (v, Z, Y))
                        if plus2:
                            ZW = Z * Wv
                            cZW = clg(ZW)
                            if cZW == cv:
                                if lZ <= L - 1:
                                    cls |= 2
                                    if wv > hb + (1 << lZ):
                                        bad("D_bd", L, (v, Z, Y))
                            elif lZ == L:
                                cls |= 128
                                d0 = det.setdefault(v, {})
                                if "4" not in d0:
                                    d0["4"] = (Z, Y, pc(Z))
                            elif lZ >= 2 and cY >= 3:
                                wZW = pc(ZW)
                                lZW = None
                                sZW = seen.get(ZW)
                                if cZW != cv - 1 or sZW is None or (sZW & KM) > k - 1:
                                    bad("DCL", L, (v, Z, Y, ZW))
                                else:
                                    lZW = (sZW & KM) - cZW + 1
                                    if lZW > L:
                                        bad("DCL", L, (v, Z, Y, ZW, lZW))
                                if wZW > (1 << L):
                                    bad("HZW", L, (v, Z, Y, ZW))
                                if wv > wZW + pc(Z) - cY + 1:
                                    bad("DCC", L, (v, Z, Y, ZW))
                                bound = (1 << L) + (1 << lZ) + 1 - cY
                                upd(locmx, ("gDC", L, lZ), wv, v)
                                d0 = det.setdefault(v, {})
                                if cY >= (1 << lZ) + 1:
                                    cls |= 32
                                    sl = bound - wv
                                    if "C" not in d0 or sl < d0["C"]:
                                        d0["C"] = sl
                                    d0.setdefault("Cl", lZ)
                                else:
                                    cls |= 64
                                    lst = d0.setdefault("R", [])
                                    if len(lst) < 4 and (Z, Y) not in [(t[0], t[1]) for t in lst]:
                                        lst.append((Z, Y, Wv, lZ, lY, pc(Z), pc(Wv), wZW, lZW, cY))
                            # lZ < 2 crossing is the T(ii) case, already counted under T
                        if cls:
                            cb[v] = cb.get(v, 0) | cls
        if len(seen) + len(fl) > maxvals:
            return None, "size"
        return (fl, cb, det, loc, locw, locmx, lc2), None

    def summary(kd, detail):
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
        dc4 = cov[(4, "DCC")] + cov[(4, "DCR")] + cov[(4, "DC4")]
        rep = "n/a" if kd not in OLD_DC4 else ("ok" if dc4 == OLD_DC4[kd] else f"MISMATCH {dc4}!={OLD_DC4[kd]}")
        nn = sum(cov[(L, "none")] for L in range(3, Lm + 1))
        print(f"--- SUMMARY K_done={kd} t={time.time()-t0:.1f}s values={len(seen)} "
              f"C1 {'PASS' if not bad else 'FAIL'}{bad[:3]} C2={st['c2']} C4={'ok' if not c4bad else c4bad[:2]} "
              f"C5={len(c5bad)} GUARDS {'PASS' if ok else 'FAIL'}")
        print("viol: " + " ".join(f"{nm}={nv[nm]}" for nm in VIOL)
              + f" -> MATH {'PASS' if mok else 'FAIL'} | REPRO {rep} none(L>=3)={nn}")
        for nm in VIOL:
            if nv[nm]:
                print(f"  {nm} wit: {GW.get(nm, [])[:3]}")
        for L in range(3, Lm + 1):
            print(f"  L={L}: " + " ".join(f"{cl}={cov[(L, cl)]}{covmx.get((L, cl), '')}"
                                          for cl in CLS if cov[(L, cl)]))
        if detail:
            print("  gDC max wt by (L,lZ): " + " ".join(f"{k_[1:]}={MX[k_]}" for k_ in sorted(MX)))
            print(f"  DCC-only min slack hist (L,lZ,slack): {sorted(dcslack.items())[:12]}")
            print(f"  DCR Y hist (L,lZ,Y):n,(maxwt,wit): "
                  + " ".join(f"{k_}:{dcrY[k_]}{dcrYmx[k_]}" for k_ in sorted(dcrY))[:900])
            top = [(w, v, (d or [])[:2]) for (w, v, d) in sorted(resid["DCR"], reverse=True)[:4]]
            print(f"  L4 DCR top (wt,v,[(Z,Y,W,lZ,lY,wtZ,wtW,wtZW,levZW,clogY)]): {top}")
            top = sorted(resid["DC4"], reverse=True)[:6]
            print("  L4 DC4 top (wt,v,(Z,Y,wtZ),oddfac): "
                  + str([(w, v, d, oddfac(v)) for (w, v, d) in top]))
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        fl, cb, det, loc, locw, locmx, lc2 = res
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
                elif bcv & 32:
                    cl = "DCC"
                elif bcv & 64:
                    cl = "DCR"
                elif bcv & 128:
                    cl = "DC4"
                else:
                    cl = "none"
                cov[(L, cl)] += 1
                wv = pc(v)
                upd(covmx, (L, cl), wv, v)
                d0 = det.get(v, {})
                if cl == "DCC":
                    dcslack[(L, d0.get("Cl"), d0.get("C"))] += 1
                if cl == "DCR":
                    for t in d0.get("R", []):
                        dcrY[(L, t[3], t[1])] += 1
                        upd(dcrYmx, (L, t[3], t[1]), wv, v)
                if L == 4 and cl in ("DCR", "DC4"):
                    lst = resid[cl]
                    lst.append((wv, v, d0.get("R") if cl == "DCR" else d0.get("4")))
                    if len(lst) > 64:
                        lst.sort(reverse=True)
                        del lst[16:]
            if k in PIN and len(seen) != PIN[k]:
                c4bad.append((k, len(seen), PIN[k]))
            del fl, res, cb, det
            st["done"] = k
        except MemoryError:
            print(f"GUARD: MemoryError committing k={k}; use last periodic SUMMARY", flush=True)
            break
        if k % 4 == 0 and k >= 24 and k != K:
            summary(k, False)
    summary(st["done"], True)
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
            print(f"memcap {memcap_mb}MB", flush=True)
    except Exception as e:  # noqa: BLE001
        print(f"memcap not set: {e!r}", flush=True)
    c = dp_table(N0)
    try:
        run(K, bud, maxvals, c)
    except MemoryError:
        print("GUARD: MemoryError in phase; use its last SUMMARY", flush=True)
    print("DONE. Exact iff final GUARDS PASS. Finite evidence only; does not prove AX-IC-0008.", flush=True)


if __name__ == "__main__":
    main()
