#!/usr/bin/env python3
"""level3_flat.py (task 33, Campaign 26). Exact, pure Python, always exits 0.

Tests Lemma F (level3_lemmas.md, task-33 addendum) on all level<=3 values
with ||n|| <= K_done:
  F-ID : level(v) = sum e(f_i) - n + 1 + Gamma for the maximal product
         flattening v = f_1...f_n (product witnesses preferred at every node),
         Gamma = sum ceil(log2 f_i) - ceil(log2 v).
  F-S  : each factor is a leaf (2) or has a minimal SUM split and no minimal
         product split; weight bounds per factor level (Lemma S / Cor 2/4).
  F-N  : number of non-power level-1 factors <= 7 (<= 4 if a level-2 factor).
Tables: signature (sorted non-power factor levels, Gamma) -> [count, max wt v,
max prod of factor weights].  Exactness guards C1 (DP), C3, C4 are repeated.
Finite evidence only; not a proof.
"""
import sys
import time
from bisect import bisect_right
from collections import Counter, defaultdict


def Mof(n):
    return (n - 1).bit_length() - 1


def clg(n):
    return (n - 1).bit_length()


def wt(n):
    return bin(n).count("1")


def enumerate_levels(K, L, budget, t0):
    seen = {2: 1}
    pw = {}          # v -> (x, y) product witness at minimal stage
    sw = {}          # v -> (x, y) sum witness at minimal stage
    srt = [None, [2]]
    done = 1
    for k in range(2, K + 1):
        new = set()
        npw, nsw = {}, {}
        lo = (1 << (k - L)) if k >= L else 0
        aborted = False
        for b in range(1, min(L, k - 1) + 1):
            for y in srt[b]:
                for x in srt[k - b]:
                    v = x + y
                    if v > lo and v not in seen:
                        new.add(v)
                        if v not in nsw:
                            nsw[v] = (x, y)
            if time.time() - t0 > budget:
                aborted = True
                break
        if not aborted:
            for a in range(1, k // 2 + 1):
                ys = srt[k - a]
                for x in srt[a]:
                    j = bisect_right(ys, lo // x)
                    for i in range(j, len(ys)):
                        y = ys[i]
                        v = x * y
                        if v not in seen:
                            new.add(v)
                            if v not in npw:
                                npw[v] = (x, y)
                if time.time() - t0 > budget:
                    aborted = True
                    break
        if aborted:
            print(f"GUARD: budget hit inside stage k={k}; stage discarded", flush=True)
            break
        for v in new:
            seen[v] = k
        pw.update(npw)
        sw.update(nsw)
        srt.append(sorted(new))
        done = k
        if k % 4 == 0:
            print(f"k={k} new={len(new)} total={len(seen)} t={time.time()-t0:.1f}s", flush=True)
    return seen, pw, sw, done


def dp_table(N0):
    INF = 10 ** 9
    c = [INF] * (N0 + 1)
    c[2] = 1
    for n in range(4, N0 + 1, 2):
        best = INF
        for a in range(2, n // 2 + 1, 2):
            best = min(best, c[a] + c[n - a])
        d = 2
        while d * d <= n:
            if n % d == 0 and (n // d) % 2 == 0:
                best = min(best, c[d] + c[n // d])
            d += 2
        c[n] = best
    return c


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 52
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 360.0
    L = 3
    t0 = time.time()
    print(f"level3_flat K={K} L={L} budget={budget}", flush=True)
    seen, pw, sw, Kd = enumerate_levels(K, L, budget, t0)
    print(f"K_done={Kd} total={len(seen)} t={time.time()-t0:.1f}s", flush=True)
    lev = lambda v: seen[v] - Mof(v)
    exact_ok = True

    # C1 on a window where all level<=3 values have ||n|| <= Kd
    N0 = 1 << min(13, max(2, Kd - L))
    c = dp_table(N0)
    bad = [n for n in range(2, N0 + 1, 2)
           if (c[n] - Mof(n) <= L and seen.get(n) != c[n])
           or (c[n] - Mof(n) > L and n in seen)]
    print(f"C1 DP n<={N0}: {'PASS' if not bad else 'FAIL'} {bad[:10]}", flush=True)
    exact_ok &= not bad
    lev1 = {v for v in seen if lev(v) == 1}
    form = {(1 << M) + (1 << t) for M in range(1, Kd) for t in range(1, M + 1)} | {2}
    ok3 = lev1 == form
    print(f"C3 level-1 forms: {'PASS' if ok3 else 'FAIL'} diff={sorted(lev1 ^ form)[:10]}")
    exact_ok &= ok3
    anchors = [(54, 8), (216, 9)] + [(6 ** r, 3 * r) for r in range(1, 6)]
    res = [(n, seen.get(n), w) for n, w in anchors if w <= Kd]
    ok4 = all(g == w for _, g, w in res)
    print(f"C4 anchors: {'PASS' if ok4 else 'FAIL'} {res}")
    exact_ok &= ok4

    # witness coherence: witnesses are genuine minimal splits
    badw = [v for v, (x, y) in pw.items() if x * y != v or seen[x] + seen[y] != seen[v]]
    badw += [v for v, (x, y) in sw.items() if x + y != v or seen[x] + seen[y] != seen[v]]
    print(f"W witnesses minimal: {'PASS' if not badw else 'FAIL'} {badw[:5]}")
    exact_ok &= not badw

    memo = {}

    def flat(v):
        r = memo.get(v)
        if r is None:
            if v in pw:
                x, y = pw[v]
                r = flat(x) + flat(y)
            else:
                r = (v,)
            memo[v] = r
        return r

    hyp_ok = True
    fid_bad, fs_bad, fn_bad = [], [], []
    facw = defaultdict(int)          # factor level -> max wt (sum-topped/leaf)
    sig = defaultdict(lambda: [0, 0, 0])
    maxn1 = Counter()
    for v in seen:
        if v not in pw or lev(v) != 3 and wt(v) < 5:
            if v not in pw:
                continue
        fs = flat(v)
        n = len(fs)
        es = [lev(f) for f in fs]
        G = sum(clg(f) for f in fs) - clg(v)
        if lev(v) != sum(es) - n + 1 + G or G < 0:
            fid_bad.append((v, fs, G))
        for f in fs:
            if f != 2 and (f in pw or f not in sw):
                fs_bad.append((v, f))
            facw[lev(f)] = max(facw[lev(f)], wt(f))
        if lev(v) != 3:
            continue
        nonpow = [f for f in fs if f & (f - 1)]
        n1 = sum(1 for f in nonpow if lev(f) == 1)
        has2 = any(lev(f) == 2 for f in nonpow)
        maxn1[(has2, n1)] += 1
        if n1 > (4 if has2 else 7):
            fn_bad.append((v, fs))
        key = (tuple(sorted(lev(f) for f in nonpow)), G)
        s = sig[key]
        pr = 1
        for f in nonpow:
            pr *= wt(f)
        s[0] += 1
        s[1] = max(s[1], wt(v))
        s[2] = max(s[2], pr)
    print(f"F-ID identity: {'PASS' if not fid_bad else 'FAIL'} {fid_bad[:5]}")
    print(f"F-S factors sum-topped/leaf: {'PASS' if not fs_bad else 'FAIL'} {fs_bad[:5]}")
    print(f"F-S max wt of flattened factors by level: {dict(sorted(facw.items()))} (expect 3:<=5, 2:<=4, 1:<=2)")
    okw = facw.get(3, 0) <= 5 and facw.get(2, 0) <= 4 and facw.get(1, 0) <= 2
    print(f"F-N non-power level-1 factor counts (has_level2, n1)->count: {dict(sorted(maxn1.items()))}")
    print(f"F-N bound: {'PASS' if not fn_bad else 'FAIL'} {fn_bad[:5]}")
    hyp_ok &= not fid_bad and not fs_bad and not fn_bad and okw
    print("signatures (nonpower factor levels, Gamma) -> [count, max wt v, max prod wt factors]:")
    for key in sorted(sig, key=lambda t: (len(t[0]), t)):
        print(f"  {key}: {sig[key]}")
    # heaviest examples per signature with prod wt > 8 (where carries must help)
    ex = defaultdict(list)
    for v in seen:
        if v in pw and lev(v) == 3 and wt(v) >= 7:
            fs = flat(v)
            nonpow = [f for f in fs if f & (f - 1)]
            pr = 1
            for f in nonpow:
                pr *= wt(f)
            if pr > 8 and len(ex[len(nonpow)]) < 6:
                ex[len(nonpow)].append((v, bin(v)[2:], [(f >> ((f & -f).bit_length() - 1), lev(f)) for f in nonpow]))
    for n in sorted(ex):
        print(f"  carry-needed examples, {n} nonpower factors: {ex[n]}")
    print("EXACTNESS (C1,C3,C4,W):", "PASS" if exact_ok else "FAIL")
    print("HYPOTHESES (F-ID, F-S, F-N):", "PASS" if hyp_ok else "FAIL")
    print(f"K_done={Kd} time={time.time()-t0:.1f}s")
    sys.exit(0)


if __name__ == "__main__":
    main()
