#!/usr/bin/env python3
"""level4_probe_v2.py (task 43, Campaign 26). Exact, pure Python stdlib, always exits 0.

Why v2: level4_probe.py (exec e649d0a9, task 42) ended `resource_exhausted` after its k=36
progress line. It printed no guard or analysis output, because all analysis ran after the full
enumeration and every minimal split of every value was kept in memory. v2 is STREAMING:
  * the level-4 values of stage k are classified as soon as stage k completes (all of their
    minimal splits lie in stages < k, which are complete), and then their split lists are freed;
  * only one minimal split (the smaller factor) is stored per product value, for flattening;
  * a cumulative, self-contained summary (with guards) is printed at every k % 4 == 0, so a later
    kill still leaves an interpretable exact prefix: "SUMMARY k=..." covers exactly ||v|| <= k;
  * an optional RLIMIT_AS soft cap turns an OOM kill into MemoryError -> stage discarded.

Definitions (see level4_feasibility.md):
level(v) = ||v||_2 - (clog v - 1).  Minimal product split v=x*y: level(v) = lev x + lev y - 1 + g,
g = clog x + clog y - clog v in {0,1}.  GOOD split: g = 1.
Level-4 classes: P_good (a g=1 split exists); R_sum (no minimal product split);
  R_<pats>[+sum] (product splits exist, all g=0); HARD = residual with every minimal product
  split having wt(x)*wt(y) > 16 (R_sum values are counted separately and are NOT in HARD).
Exactness guards:
  C1  DP cross-check of ||n|| for even n <= N0 (all n with ||n|| <= K_done), both directions.
  C2  level identity, g in {0,1} and ||x||+||y|| = k for every recorded split.
  C3  level<=2 values have wt <= 2^level (proved theorems).
  C4  stage totals reproduce the v1 receipt (k=4..36 totals), an independent rerun anchor.
  C5  for level-4 v <= N0: the recorded split set == the DP's set of minimal product splits,
      and the sum-topped flag == the DP's minimal sum split existence.
  GUARD  an interrupted stage (time, size, MemoryError) is discarded.
PASS (per summary) iff C1 PASS, C2=0, C3=0, C4 ok-so-far, C5=0.
Finite evidence only; not a proof.
Usage: python level4_probe_v2.py [K=36] [budget_s=25] [maxvals=2500000] [memcap_mb=1500]
"""
import sys
import time
from bisect import bisect_right
from collections import Counter, defaultdict

L = 4
N0 = 3000
V1_TOTALS = {4: 7, 8: 57, 12: 467, 16: 3648, 20: 21384, 24: 86145,
             28: 254909, 32: 611096, 36: 1269984}


def clg(n):
    return (n - 1).bit_length()


def Mof(n):
    return clg(n) - 1


def wt(n):
    return bin(n).count("1")


def oddpart(n):
    return n >> ((n & -n).bit_length() - 1)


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


def dp_splits(c, n):
    prods = set()
    d = 2
    while d * d <= n:
        if n % d == 0 and (n // d) % 2 == 0 and c[d] + c[n // d] == c[n]:
            prods.add((d, n // d))
        d += 2
    has_sum = any(c[a] + c[n - a] == c[n] for a in range(2, n // 2 + 1, 2))
    return prods, has_sum


class Stats:
    def __init__(self):
        self.c2 = 0
        self.c3 = []
        self.c4 = []
        self.c5 = []
        self.lev3_viol = 0
        self.viol4 = []
        self.maxwt = Counter()
        self.levcount = Counter()
        self.cls = Counter()
        self.clsmax = {}
        self.wt_hist = defaultdict(Counter)
        self.hard_n = 0
        self.hard_wt = Counter()
        self.hard_cls = Counter()
        self.hard_top = []
        self.hard_minpair = Counter()     # (wt x, wt y) of the min-wt-product split, lev order
        self.hard_topo = Counter()        # per HARD value: which split kinds exist
        self.hard_f3 = {}                 # f3 -> [count, sumonly?, wt]
        self.hard_f3_pair = Counter()     # (wt f2, wt f3) over all (2,3) splits of HARD values
        self.hard_14_y = Counter()        # (1,4)-only HARD: wt of level-4 factor
        self.topo23 = Counter()
        self.topo23max = {}
        self.sig = {}


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 25.0
    maxvals = int(sys.argv[3]) if len(sys.argv) > 3 else 2_500_000
    memcap_mb = int(sys.argv[4]) if len(sys.argv) > 4 else 1500
    t0 = time.time()
    try:
        import resource
        cap = memcap_mb * 1024 * 1024
        soft, hardlim = resource.getrlimit(resource.RLIMIT_AS)
        if hardlim == resource.RLIM_INFINITY or hardlim > cap:
            resource.setrlimit(resource.RLIMIT_AS, (cap, hardlim))
            print(f"memcap RLIMIT_AS soft={memcap_mb}MB", flush=True)
    except Exception as e:  # noqa: BLE001
        print(f"memcap not set: {e!r}", flush=True)

    c = dp_table(N0)
    print(f"DP table n<={N0} built, max ||n||={max(x for x in c[2::2])} t={time.time()-t0:.1f}s",
          flush=True)

    seen = {2: 1}
    first = {}
    srt = [None, [2]]
    St = Stats()
    memo = {}
    done = 1

    def lev(v):
        return seen[v] - Mof(v)

    def flat(v):
        r = memo.get(v)
        if r is None:
            x = first.get(v)
            r = (v,) if x is None else flat(x) + flat(v // x)
            memo[v] = r
        return r

    def stage(k):
        lo = (1 << (k - L)) if k >= L else 0
        hi4 = (1 << (k - 3)) if k >= 4 else 0
        new = set()
        nsum = set()
        npw4 = defaultdict(list)
        nfirst = {}
        for b in range(1, min(L, k - 1) + 1):
            if b > k - b:
                break
            for y in srt[b]:
                for x in srt[k - b]:
                    v = x + y
                    if v > lo and v not in seen:
                        new.add(v)
                        nsum.add(v)
            if time.time() - t0 > budget:
                return None, "time"
        for a in range(1, k // 2 + 1):
            ys = srt[k - a]
            for x in srt[a]:
                j = bisect_right(ys, lo // x)
                for y in ys[j:]:   # slice copy is O(n-j); islice would skip O(j) per x
                    v = x * y
                    if v not in seen:
                        new.add(v)
                        if v <= hi4:
                            npw4[v].append((x, y) if x <= y else (y, x))
                        elif v not in nfirst:
                            nfirst[v] = x if x <= y else y
            if time.time() - t0 > budget:
                return None, "time"
        if len(seen) + len(new) > maxvals:
            return None, "size"
        return (new, nsum, npw4, nfirst, hi4), None

    def classify(v, k, splits, is_sum):
        w = wt(v)
        if w > 16:
            St.viol4.append(v)
        for x, y in splits:
            g = clg(x) + clg(y) - clg(v)
            if g not in (0, 1) or 4 != lev(x) + lev(y) - 1 + g or seen[x] + seen[y] != k:
                St.c2 += 1
        if v <= N0:
            dprod, dsum = dp_splits(c, v)
            if dprod != set(splits) or dsum != is_sum:
                St.c5.append(v)
        good = any(clg(x) + clg(y) - clg(v) == 1 for x, y in splits)
        if good:
            cl = "P_good"
        elif not splits:
            cl = "R_sum"
        else:
            pats = sorted({tuple(sorted((lev(x), lev(y)))) for x, y in splits})
            cl = "R_" + "+".join(f"{a}{b}" for a, b in pats) + ("+sum" if is_sum else "")
            has23s = has23p = has14 = False
            for x, y in splits:
                if tuple(sorted((lev(x), lev(y)))) == (2, 3):
                    f3 = x if lev(x) == 3 else y
                    f2 = y if f3 == x else x
                    so = f3 not in first
                    key = ("f3_sumonly" if so else "f3_prod",
                           "f2_sumonly" if f2 not in first else "f2_prod")
                    St.topo23[key] += 1
                    if w > St.topo23max.get(key, (0,))[0]:
                        St.topo23max[key] = (w, v, f2, f3)
                    if so:
                        has23s = True
                    else:
                        has23p = True
                else:
                    has14 = True
            if all(wt(x) * wt(y) > 16 for x, y in splits):
                St.hard_n += 1
                St.hard_wt[w] += 1
                St.hard_cls[cl] += 1
                St.hard_top.append((w, v, oddpart(v), splits[:3]))
                if len(St.hard_top) > 400:
                    St.hard_top.sort(reverse=True)
                    del St.hard_top[40:]
                bx, by = min(splits, key=lambda s: wt(s[0]) * wt(s[1]))
                if lev(bx) > lev(by):
                    bx, by = by, bx
                St.hard_minpair[(lev(bx), wt(bx), lev(by), wt(by))] += 1
                St.hard_topo[("23sum" if has23s else "") + ("23prod" if has23p else "")
                             + ("14" if has14 else "")] += 1
                for x, y in splits:
                    lx, ly = lev(x), lev(y)
                    if (lx, ly) in ((2, 3), (3, 2)):
                        f3 = x if lx == 3 else y
                        f2 = y if f3 == x else x
                        St.hard_f3_pair[(wt(f2), wt(f3))] += 1
                        e = St.hard_f3.setdefault(f3, [0, f3 not in first, wt(f3)])
                        e[0] += 1
                if not (has23s or has23p):
                    for x, y in splits:
                        St.hard_14_y[wt(x if lev(x) == 4 else y)] += 1
        St.cls[cl] += 1
        St.wt_hist[cl][w] += 1
        if w > St.clsmax.get(cl, (0,))[0]:
            St.clsmax[cl] = (w, v, oddpart(v), splits[:2])
        if cl != "P_good":
            fs = flat(v)
            nonpow = [f for f in fs if oddpart(f) > 1]
            levs = tuple(sorted((lev(f) for f in nonpow), reverse=True))
            Gam = sum(clg(f) for f in fs) - clg(v)
            key = (cl.split("+sum")[0], levs, Gam)
            ent = St.sig.setdefault(key, [0, 0, None])
            ent[0] += 1
            if w > ent[1]:
                ent[1], ent[2] = w, (v, oddpart(v), fs)

    def summary(kd, detail):
        bad = []
        for n in range(2, N0 + 1, 2):
            if c[n] > kd:
                continue
            inlev = c[n] - Mof(n) <= L
            if inlev and seen.get(n) != c[n]:
                bad.append(n)
            if (not inlev) and n in seen:
                bad.append(n)
        ok = (not bad) and St.c2 == 0 and not St.c3 and not St.c4 and not St.c5
        print(f"\n===== SUMMARY k={kd} (exact for all values with ||v||<={kd}) "
              f"t={time.time()-t0:.1f}s =====")
        print(f"C1 DP n<={N0}: {'PASS' if not bad else 'FAIL'} {bad[:10]}")
        print(f"C2 failures={St.c2}  C3 failures={len(St.c3)} {St.c3[:5]}  "
              f"C4 mismatches={St.c4}  C5 failures={len(St.c5)} {St.c5[:5]}")
        print(f"GUARDS {'PASS' if ok else 'FAIL'} at K_done={kd}")
        print(f"values={len(seen)} per level={dict(sorted(St.levcount.items()))} "
              f"maxwt per level={dict(sorted(St.maxwt.items()))}")
        print(f"level-3 wt>8 (claim under review)={St.lev3_viol}  "
              f"AX-IC-0008 level-4 wt>16 violations={len(St.viol4)} {St.viol4[:5]}")
        print("level-4 classes: count / max (wt, v, odd, splits) / wt hist")
        for cl in sorted(St.cls):
            print(f"  {cl:18s} n={St.cls[cl]:8d} max={St.clsmax[cl]}")
            if detail:
                print(f"      hist={dict(sorted(St.wt_hist[cl].items()))}")
        print(f"HARD n={St.hard_n} wt hist={dict(sorted(St.hard_wt.items()))}")
        print(f"  HARD by class={dict(St.hard_cls)}")
        print(f"  HARD split-kind topology={dict(St.hard_topo)}")
        print(f"  HARD min-product split (lev x, wt x, lev y, wt y)={dict(St.hard_minpair)}")
        print(f"  HARD (2,3) splits (wt f2, wt f3)={dict(sorted(St.hard_f3_pair.items()))}")
        print(f"  HARD (1,4)-only: wt of level-4 factor={dict(sorted(St.hard_14_y.items()))}")
        f3s = St.hard_f3
        if f3s:
            odd = Counter()
            for f3, (cnt, so, w3) in f3s.items():
                odd[(oddpart(f3), so, w3)] += cnt
            wts = Counter(e[2] for e in f3s.values())
            print(f"  HARD level-3 factors: distinct f3={len(f3s)} distinct odd parts="
                  f"{len({oddpart(f) for f in f3s})} wt(f3) hist(distinct)={dict(sorted(wts.items()))} "
                  f"sumonly(distinct)={sum(1 for e in f3s.values() if e[1])}")
            if detail:
                print("  top f3 odd parts (odd, sumonly, wt) -> uses:")
                for key, cnt in odd.most_common(25):
                    print(f"     {key} {cnt}")
        print("(2,3,0) split topology over all residual values: n / max (wt, v, f2, f3)")
        for key in sorted(St.topo23):
            print(f"  {key} n={St.topo23[key]} max={St.topo23max[key]}")
        if detail:
            print("residual flattened signatures (class, levels desc, Gamma) -> n, max wt, witness:")
            for key in sorted(St.sig, key=lambda s: (s[0], s[1], s[2])):
                n_, mw, wit = St.sig[key]
                print(f"  {key} n={n_} maxwt={mw} wit={wit}")
            St.hard_top.sort(reverse=True)
            del St.hard_top[40:]
            print("HARD top (wt, v, odd, splits):")
            for h in St.hard_top[:20]:
                print("   ", h)
        sys.stdout.flush()

    for k in range(2, K + 1):
        try:
            res, why = stage(k)
        except MemoryError:
            res, why = None, "MemoryError"
        if res is None:
            print(f"GUARD: {why} inside stage k={k}; stage discarded", flush=True)
            break
        new, nsum, npw4, nfirst, hi4 = res
        try:
            for v in new:
                seen[v] = k
            first.update(nfirst)
            for v, lst in npw4.items():
                first[v] = min(lst)[0]
            srt.append(sorted(new))
            for v in new:
                l_ = k - Mof(v)
                w = wt(v)
                St.levcount[l_] += 1
                if w > St.maxwt[l_]:
                    St.maxwt[l_] = w
                if l_ <= 2 and w > (1 << l_):
                    St.c3.append(v)
                if l_ == 3 and w > 8:
                    St.lev3_viol += 1
                if l_ == 4:
                    classify(v, k, sorted(set(npw4.get(v, ()))), v in nsum)
            # level-<=3 first splits: C2-type identity check on the stored witness
            for v, x in nfirst.items():
                y = v // x
                g = clg(x) + clg(y) - clg(v)
                if g not in (0, 1) or k - Mof(v) != lev(x) + lev(y) - 1 + g:
                    St.c2 += 1
            if k in V1_TOTALS and V1_TOTALS[k] != len(seen):
                St.c4.append((k, len(seen), V1_TOTALS[k]))
            del new, nsum, npw4, nfirst, res
            done = k
        except MemoryError:
            print(f"GUARD: MemoryError while committing stage k={k}; stopping. Final summary "
                  f"is labelled K_done={done} but its class stats MAY include part of stage {k}; "
                  f"use the last periodic SUMMARY as authoritative.", flush=True)
            break
        print(f"k={k} total={len(seen)} lev4={St.levcount[4]} HARD={St.hard_n} "
              f"t={time.time()-t0:.1f}s", flush=True)
        if k % 4 == 0 and k >= 20 and k != K:
            summary(k, detail=(k >= 28))
    summary(done, detail=True)
    print(f"DONE K_done={done}. PASS iff final GUARDS PASS. Finite evidence only.", flush=True)


if __name__ == "__main__":
    main()
