#!/usr/bin/env python3
"""sl_u.py (task 47, Campaign 26). Exact, pure Python stdlib, always exits 0. Finite evidence only.

Purpose: test the top-stripping route to H1 (checkpoints/task47_checkpoint.md sections 3-4).
For a gamma=0 split v = X*y, X = 2^a(2^s+1), level(X)=1, N = clog y:
    v >> a = 2^(N+s) + u,  0 < u < 2^N,  u even,  so  wt(v) = 1 + wt(u)          (identity U, guard C8)
Predicate P(split): level(u) <= L-1, or (level(u) == L and u has a minimal sum split).
Under H_{<L} and Lemma S_L, P implies wt(v) <= 2^(L-1)+2 (= H1 bound).          (consistency C9)
Measured per (L, only1): #core values with a level-1 split, #with NO P-split (U-fails), max wt of
U-fails, histogram of best (level(u), class(u)) over U-fails.
Exactness of level(u) lookup: if level(u) <= L <= Lm then ||u|| <= ||y|| < k, so u is in `seen`;
u not in seen  =>  level(u) > L  (coded ul = 99).

Enumeration and guards C1, C2, C4, C5 identical to sl_core.py (exp 12 receipt: GUARDS PASS).
  C6 complement identity, C7 level-1 odd part = 2^s+1, C8 identity U, C9 = #(P-split and wt > 2^(L-1)+2).
GUARDS (exactness) PASS iff C1 PASS, C2=0, C4 ok, C5=0.  MATH PASS iff C6=C7=C8=C9=0.
Detail is printed at EVERY periodic summary (k % 4 == 0, k >= 16) so a wall-clock kill keeps data.
Usage: python sl_u.py [PHASES=4:36,5:31] [budgets_s=10,12] [maxvals=3200000] [memcap_mb=1500]
"""
import sys
import time
from bisect import bisect_right
from collections import Counter

N0 = 3000
V1_TOTALS = {4: 7, 8: 57, 12: 467, 16: 3648, 20: 21384, 24: 86145,
             28: 254909, 32: 611096, 36: 1269984}
KM = 63
UCL = ("sum", "core", "oth", "pow", "none")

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
    c5bad = []
    c5done = set()
    done = 1
    cnt4 = 1
    G = {"c2": 0, "c4": [], "c6": 0, "c6w": [], "c7": 0, "c7w": [], "c8": 0, "c8w": [],
         "c9": 0, "c9w": []}
    pcnt, pmax, pwit, pover = Counter(), {}, {}, Counter()
    us_n = Counter()      # (L, only1) -> #core v with a level-1 split
    us_f = Counter()      # (L, only1) -> #U-fails (no P split)
    us_fmax = {}          # (L, only1) -> (max wt among U-fails, v, best (ul, ucls))
    us_pmax = {}          # (L, only1) -> (max wt among P-pass, v)
    us_fh = {}            # (L, only1) -> Counter of best (ul, ucls) among U-fails
    us_fw = {}            # (L, only1) -> Counter of wt among U-fails
    tight = Counter()     # (L, only1) -> #(wt == 2^(L-1)+2)
    tightP = Counter()    # ... of which have a P split
    print(f"=== PHASE Lm={Lm} K={K} budget={budget}s ===", flush=True)

    def stage(k):
        lo = (1 << (k - Lm)) if k > Lm else 0
        fl = {}
        rec = {}
        lc2 = 0
        loc = {"c6": [], "c6n": 0, "c7": [], "c7n": 0, "c8": [], "c8n": 0}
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
                    if g not in (0, 1) or k - cv + 1 != lx + ly - 1 + g:
                        lc2 += 1
                    if g == 1:
                        bits = 2
                    elif xpow or y & (y - 1) == 0:
                        bits = 4
                    else:
                        m = lx if lx < ly else ly
                        bits = 8 | (1 << (m + 4))
                        if m == 1:
                            if lx == 1:
                                Xf, yf, N = x, y, cy
                            else:
                                Xf, yf, N = y, x, cx
                            a2 = (Xf & -Xf).bit_length() - 1
                            Xo = Xf >> a2
                            wv = pc(v)
                            if Xo < 3 or (Xo - 1) & (Xo - 2) != 0:
                                loc["c7n"] += 1
                                if len(loc["c7"]) < 5:
                                    loc["c7"].append((v, Xf, yf))
                                continue_rec = False
                            else:
                                continue_rec = True
                                s = (Xo - 1).bit_length() - 1
                                rp = ((1 << N) - yf) * Xo
                                if not (0 < rp < (1 << N)) or wv != 1 + N - pc(rp - 1):
                                    loc["c6n"] += 1
                                    if len(loc["c6"]) < 5:
                                        loc["c6"].append((v, Xf, yf))
                                u = (v >> a2) - (1 << (N + s))
                                if not (0 < u < (1 << N)) or u & 1 or wv != 1 + pc(u):
                                    loc["c8n"] += 1
                                    if len(loc["c8"]) < 5:
                                        loc["c8"].append((v, Xf, yf, u))
                                    continue_rec = False
                            if continue_rec:
                                L = k - cv + 1
                                su = seen.get(u)
                                if su is None:
                                    ul, uc = 99, 4
                                else:
                                    ul = (su & KM) - (clg(u) - 1)
                                    fu = su >> 6
                                    if u & (u - 1) == 0:
                                        uc = 3
                                    elif fu & 1:
                                        uc = 0
                                    elif fu & 7 == 0:
                                        uc = 1
                                    else:
                                        uc = 2
                                P = ul <= L - 1 or (ul == L and uc == 0)
                                r0 = rec.get(v)
                                if P:
                                    rec[v] = 0
                                elif r0 is None or (r0 != 0 and (ul, uc) < r0):
                                    rec[v] = (ul, uc)
                    fl[v] = fl.get(v, 0) | bits
        if len(seen) + len(fl) > maxvals:
            return None, "size"
        return (fl, rec, lc2, loc), None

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
        ok = not bad and G["c2"] == 0 and not G["c4"] and not c5bad
        mok = G["c6"] == 0 and G["c7"] == 0 and G["c8"] == 0 and G["c9"] == 0
        print(f"--- SUMMARY Lm={Lm} K_done={kd} t={time.time()-t0:.1f}s values={len(seen)}")
        print(f"C1 {'PASS' if not bad else 'FAIL'} {bad[:5]} C2={G['c2']} C4={G['c4'] or 'ok'} "
              f"C5={len(c5bad)} {c5bad[:3]} GUARDS {'PASS' if ok else 'FAIL'} at K_done={kd} | "
              f"C6={G['c6']} {G['c6w'][:2]} C7={G['c7']} {G['c7w'][:2]} C8={G['c8']} {G['c8w'][:2]} "
              f"C9={G['c9']} {G['c9w'][:2]} MATH {'PASS' if mok else 'FAIL'}")
        print("core by (L,pattern): count maxwt n(wt>2^(L-1)+2) witness")
        for kk in sorted(pcnt):
            print(f"  {kk}: {pcnt[kk]} {pmax[kk]} {pover[kk]} {pwit[kk]}")
        print("U-route by (L, only1): n  Ufails  maxwt(Ufail: wt,v,best)  maxwt(Ppass: wt,v)  "
              "tight(wt=2^(L-1)+2) tightWithP")
        for kk in sorted(us_n):
            print(f"  ({kk[0]},{int(kk[1])}): {us_n[kk]} {us_f[kk]} {us_fmax.get(kk)} "
                  f"{us_pmax.get(kk)} {tight[kk]} {tightP[kk]}")
        print("U-fail best (level(u), class(u)) hist; and U-fail wt hist:")
        for kk in sorted(us_fh):
            h = {f"{a}{UCL[b]}": n for (a, b), n in sorted(us_fh[kk].items())}
            print(f"  ({kk[0]},{int(kk[1])}): {h} | wt {dict(sorted(us_fw[kk].items()))}")
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        fl, rec, lc2, loc = res
        try:
            new = sorted(fl)
            for v in new:
                seen[v] = k | (fl[v] << 6)
            srt.append(new)
            G["c2"] += lc2
            for key in ("c6", "c7", "c8"):
                G[key] += loc[key + "n"]
                G[key + "w"].extend(loc[key])
            for v in new:
                f = fl[v]
                L = k - clg(v) + 1
                if L <= 4:
                    cnt4 += 1
                if v <= N0:
                    keepflags[v] = f
                if f & 7:
                    continue
                w = pc(v)
                pat = tuple(m for m in range(1, Lm + 1) if f >> (m + 4) & 1)
                kk = (L, pat)
                pcnt[kk] += 1
                if w > pmax.get(kk, 0):
                    pmax[kk] = w
                    pwit[kk] = v
                if w > (1 << (L - 1)) + 2:
                    pover[kk] += 1
                if pat and pat[0] == 1:
                    r0 = rec.get(v)
                    if r0 is None:
                        continue  # only C7/C8-failing level-1 splits; counted there
                    key = (L, pat == (1,))
                    us_n[key] += 1
                    if w == (1 << (L - 1)) + 2:
                        tight[key] += 1
                        if r0 == 0:
                            tightP[key] += 1
                    if r0 == 0:
                        if w > (1 << (L - 1)) + 2:
                            G["c9"] += 1
                            if len(G["c9w"]) < 5:
                                G["c9w"].append((v, L, w))
                        if w > us_pmax.get(key, (0,))[0]:
                            us_pmax[key] = (w, v)
                    else:
                        us_f[key] += 1
                        us_fh.setdefault(key, Counter())[r0] += 1
                        us_fw.setdefault(key, Counter())[w] += 1
                        if w > us_fmax.get(key, (0,))[0]:
                            us_fmax[key] = (w, v, r0)
            if k in V1_TOTALS and V1_TOTALS[k] != cnt4:
                G["c4"].append((k, cnt4, V1_TOTALS[k]))
            del fl, res, rec
            done = k
        except MemoryError:
            print(f"GUARD: MemoryError committing k={k}; use last periodic SUMMARY", flush=True)
            break
        if k % 4 == 0:
            print(f"k={k} tot={len(seen)} new={len(new)} t={time.time()-t0:.1f}s", flush=True)
        if k % 4 == 0 and k >= 16 and k != K:
            summary(k)
    summary(done)
    print(f"END PHASE Lm={Lm} K_done={done}", flush=True)
    seen.clear()
    srt.clear()


def main():
    spec = sys.argv[1] if len(sys.argv) > 1 else "4:36,5:31"
    phases = [tuple(int(t) for t in p.split(":")) for p in spec.split(",")]
    buds = [float(b) for b in (sys.argv[2] if len(sys.argv) > 2 else "10,12").split(",")]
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
    for i, (Lm, K) in enumerate(phases):
        bud = buds[i] if i < len(buds) else buds[-1]
        try:
            run_phase(Lm, K, bud, maxvals, c)
        except MemoryError:
            print(f"GUARD: MemoryError in phase Lm={Lm}; use its last SUMMARY", flush=True)
    print("DONE. Per phase: exact iff its final GUARDS PASS. Finite evidence only.", flush=True)


if __name__ == "__main__":
    main()
