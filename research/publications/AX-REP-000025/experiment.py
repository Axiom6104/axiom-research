#!/usr/bin/env python3
"""dcr_a4.py -- task 58, Campaign 26. Pure stdlib, exact integers, always exits 0. Finite evidence only.

Light, Part-A-only successor of dcr_core2.py (whose request produced no receipt in tasks 56/57; total
budget there was ~230 s). This script has a single 55 s budget and no Part B.

Gamma family: X_i = 2^{a_i}+1, P = prod X_i, L = floor(log2 P), A = sum a_i, m = L-A, Lf = j-m.
Gamma-bound (target): wt(P) <= 2^Lf.  No-gamma1 = every bipartition S|T has m = m_S+m_T+1.

Enumeration (prefix-complete): prefixes a_1<=..<=a_{j-1} <= PBOX[j], and ALL a_j in [a_{j-1}, bitlen(Q0)-1]
(a_j >= bitlen(Q0) gives a proved gamma=1 split; spot-checked by guard TAIL).

Guards (proved identities; any FAIL invalidates the hand lemma it names):
  NB, RID, WQ, WP (Lemma N), HRX (Cor HR-exact), DJ, BIG, SBL, WA (Cor W), PROPF (Prop F), TB, dm, mrange.

PRE-REGISTERED hypothesis (task 58, see gamma_af.md):
  H-AF: if P is no-gamma1 and HR_i fails for EVERY i (wt(P) > wt(P/X_i) for all i), then wt(P) <= 2^(Lf-1).
  Known tight instance: (1,2,2,2,2,2), P = 9375, wt 8, Lf 4.
  Counter AFhalf = #{all-HR-fail tuples with wt(P) > 2^(Lf-1)}.  AFhalf > 0 on a COMPLETE row refutes H-AF.
Also reported: AF count, max (wt(P) - max_i wt(Q_i)) on AF tuples, HRmin (HR at a_min), and examples.
"""
import sys
import time
from collections import Counter
from itertools import combinations_with_replacement as cwr

T0 = time.time()
BUDGET = 55.0
PBOX = {2: 400, 3: 80, 4: 34, 5: 20, 6: 15, 7: 10, 8: 8, 9: 7}


def wt(n):
    return bin(n).count("1")


def mval(P, A):
    return P.bit_length() - 1 - A


def carries(x, y):
    return wt(x) + wt(y) - wt(x + y)


def analyze(tup, xs, P, w, L, gfail):
    """Per distinct exponent: Lemma N data. Returns dict with flags and per-a wt(Q)."""
    hr_any = dj_any = big_any = False
    hr_max = hr_min = None
    wqs = []
    info = []
    seen_a = set()
    for i in range(len(tup) - 1, -1, -1):
        a = tup[i]
        if a in seen_a:
            continue
        seen_a.add(a)
        X = xs[i]
        Qi = P // X
        K = L - a
        if Qi * X != P or Qi.bit_length() != K:
            gfail.append(("NB", tup, a))
            continue
        s = (1 << K) - Qi
        r = P - (1 << L)
        if s < 1 or r < 0 or r != (1 << K) - s * X:
            gfail.append(("RID", tup, a))
        wq = wt(Qi)
        if wq != K - wt(s - 1):
            gfail.append(("WQ", tup, a))
        if w != 1 + K - wt(s * X - 1):
            gfail.append(("WP", tup, a))
        hr = w <= wq
        crit = wt((s << a) + s - 1) >= wt(s - 1) + 1
        if hr != crit:
            gfail.append(("HRX", tup, a))
        dj = s <= (1 << a)
        if dj and not hr:
            gfail.append(("DJ", tup, a))
        if 3 * a >= L and not dj:
            gfail.append(("BIG", tup, a))
        if (s - 1).bit_length() > L - 2 * a:
            gfail.append(("SBL", tup, a))
        if w <= a and not hr:
            gfail.append(("WA", tup, a))
        if hr_max is None:
            hr_max = hr
        hr_min = hr  # last processed = smallest a
        hr_any |= hr
        dj_any |= dj
        big_any |= 3 * a >= L
        wqs.append(wq)
        info.append((a, s, carries(s << a, s - 1), wt(s) - 1, wq))
    return dict(hr_any=hr_any, hr_max=bool(hr_max), hr_min=bool(hr_min), dj_any=dj_any,
                big_any=big_any, wqs=wqs, info=info)


def prop_f(gfail):
    nchk = 0
    for j in range(2, 11):
        N = 1 << (j - 1)
        pre = tuple(1 << t for t in range(j - 1))
        Q0 = (1 << N) - 1
        pp = 1
        for a in pre:
            pp *= (1 << a) + 1
        if pp != Q0:
            gfail.append(("PROPF_chain", j))
        for b in range(N // 2, N):
            P = Q0 * ((1 << b) + 1)
            m = mval(P, sum(pre) + b)
            nchk += 1
            if wt(P) != N or m != 1:
                gfail.append(("PROPF", pre + (b,), wt(P), m))
    return nchk


def no_g1(tup, xs, P, A, m, j):
    half = 1 << (j - 1)
    prodS = [1] * half
    sumS = [0] * half
    for mask in range(1, half):
        low = mask & -mask
        i = low.bit_length() - 1
        prev = mask ^ low
        prodS[mask] = prodS[prev] * xs[i]
        sumS[mask] = sumS[prev] + tup[i]
        dm = m - mval(prodS[mask], sumS[mask]) - mval(P // prodS[mask], A - sumS[mask])
        if dm not in (0, 1):
            return None
        if dm == 0:
            return False
    return True


def main():
    print("=== dcr_a4: Gamma family, prefix-complete; Lemma N guards; H-AF test ===", flush=True)
    gfail = []
    viol = []
    nf = prop_f(gfail)
    print(f"PROPF checked {nf} tuples; guard fails so far {len(gfail)}", flush=True)
    complete = []
    af_ex = []
    af_top = []  # AF tuples with largest wt/2^Lf
    resid_ex = []
    tot = Counter()
    af_maxdelta = None
    stop = False
    for j in range(2, 10):
        B = PBOX[j]
        st = Counter()
        done = True
        npre = cnt = 0
        for pre in cwr(range(1, B + 1), j - 1):
            npre += 1
            if (npre & 127) == 0 and time.time() - T0 > BUDGET:
                done = False
                break
            xpre = [(1 << a) + 1 for a in pre]
            Q0 = 1
            for x in xpre:
                Q0 *= x
            A0 = sum(pre)
            mQ0 = mval(Q0, A0)
            hi = Q0.bit_length() - 1
            bt = hi + 1
            if bt >= pre[-1]:
                Pt = Q0 * ((1 << bt) + 1)
                if mval(Pt, A0 + bt) != mQ0:
                    gfail.append(("TAIL", pre, bt))
            for b in range(pre[-1], hi + 1):
                cnt += 1
                tup = pre + (b,)
                xs = xpre + [(1 << b) + 1]
                P = Q0 * xs[-1]
                A = A0 + b
                L = P.bit_length() - 1
                m = L - A
                if m < 0 or m > j - 1:
                    gfail.append(("mrange", tup, m))
                Lf = j - m
                w = wt(P)
                if w > (1 << Lf):
                    viol.append((tup, w, Lf))
                if m == 0:
                    st["M0"] += 1
                    continue
                dm0 = m - mQ0
                if dm0 not in (0, 1):
                    gfail.append(("dm", tup, dm0))
                if dm0 == 0:
                    st["G1"] += 1
                    continue
                ng = no_g1(tup, xs, P, A, m, j)
                if ng is None:
                    gfail.append(("dm", tup))
                    continue
                if not ng:
                    st["G1"] += 1
                    continue
                st["noG1"] += 1
                d = analyze(tup, xs, P, w, L, gfail)
                tb = P.bit_length() - (tup[0] - 1)
                if w > tb:
                    gfail.append(("TB", tup))
                st["HRany"] += int(d["hr_any"])
                st["HRmax"] += int(d["hr_max"])
                st["HRmin"] += int(d["hr_min"])
                st["DJany"] += int(d["dj_any"])
                if tb > (1 << Lf):
                    st["core"] += 1
                    if not d["dj_any"]:
                        st["coreR"] += 1
                        if w > tup[-1]:
                            st["core_notDJnotWA"] += 1
                        if len(resid_ex) < 20:
                            resid_ex.append((tup, w, Lf, d["info"]))
                if not d["hr_any"]:
                    st["AF"] += 1
                    delta = w - max(d["wqs"]) if d["wqs"] else None
                    if delta is not None and (af_maxdelta is None or delta > af_maxdelta[0]):
                        af_maxdelta = (delta, tup, w, Lf)
                    if w > (1 << (Lf - 1)):
                        st["AFhalf"] += 1
                    if w == (1 << (Lf - 1)):
                        st["AFtightHalf"] += 1
                    ratio = w / (1 << Lf)
                    af_top.append((ratio, tup, w, Lf))
                    af_top.sort(key=lambda t: -t[0])
                    del af_top[12:]
                    if len(af_ex) < 25:
                        af_ex.append((tup, w, Lf, d["wqs"]))
        tot.update(st)
        if done:
            complete.append(j)
        print(f"j={j} prefix<={B} {'COMPLETE' if done else 'PARTIAL'} npre={npre} n={cnt} M0={st['M0']} "
              f"G1={st['G1']} noG1={st['noG1']} HRany={st['HRany']} HRmax={st['HRmax']} HRmin={st['HRmin']} "
              f"DJany={st['DJany']} core={st['core']} coreR={st['coreR']} "
              f"core_notDJnotWA={st['core_notDJnotWA']} AF={st['AF']} AFhalf={st['AFhalf']} "
              f"AFtightHalf={st['AFtightHalf']} t={time.time()-T0:.1f}s", flush=True)
        if not done:
            stop = True
            break
    print(f"VIOL={len(viol)} {viol[:4]}")
    print(f"totals {dict(sorted(tot.items()))}")
    print(f"AF max (wt(P)-max wt(Q_i)): {af_maxdelta}")
    print(f"AF top by wt/2^Lf (ratio,tup,wt,Lf): {[(round(a, 4), b, c, d) for a, b, c, d in af_top]}")
    print(f"AF examples (tup,wt,Lf,[wt(Q_i) by distinct a, desc]): {af_ex}")
    print(f"core residual (no DJ) examples (tup,wt,Lf,[(a,s,carries,wt(s)-1,wt(Q))]): {resid_ex}")
    hit = ("(1, 2, 2, 2, 2, 2)" in str(af_ex)) or any(t[1] == (1, 2, 2, 2, 2, 2) for t in af_top)
    print(f"WATCH 9375=(1,2,2,2,2,2) seen in AF lists: {hit}")
    print(f"GUARDS {'PASS' if not gfail else 'FAIL ' + str(gfail[:6]) + ' n=' + str(len(gfail))} "
          f"complete j: {complete} {'(stopped by budget)' if stop else ''}", flush=True)
    print(f"DONE t={time.time()-T0:.1f}s. Exact iff GUARDS PASS. Finite evidence only; not a proof.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as e:  # noqa
        print(f"ERROR {type(e).__name__}: {e}", flush=True)
    sys.exit(0)
