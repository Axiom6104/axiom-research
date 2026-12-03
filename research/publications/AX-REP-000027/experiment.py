#!/usr/bin/env python3
"""gamma_pg.py -- task 60, Campaign 26. Pure stdlib, exact integers only, always exits 0. Finite computation.

Gamma family: X_i = 2^a_i + 1, P = prod X_i, A = sum a_i, m = bitlen(P)-1-A, Lf = j-m.
no-gamma1: bitlen(P_S)+bitlen(P_T) == bitlen(P) for EVERY bipartition S|T.
Lemma PG (haf_small_j.md s.1, hand proof): for sorted a_1<=..<=a_j with the split {j}|rest not gamma=1,
  2^(max(bitlen N_k, A_k+M) + a_{k+1}(j-k)) <= N_k (2^a_{k+1}+1)^(j-k)  for all 0<=k<j,
  where N_k = prod_{i<=k} X_i, A_k = sum_{i<=k} a_i, and M = required lower bound on m (0 = no filter).
  Admissible a_{k+1} form a finite initial segment => the DFS below enumerates a SUPERSET of all sorted
  no-gamma1 tuples of length j (with m >= M) EXACTLY; every leaf is then tested exactly.

Mode A: all j-tuples (M=0), j = 2.. while time allows.  Per COMPLETE j:
  VIOL (no-gamma1 with wt(P) > 2^Lf), AF (no-gamma1 and wt(P) > wt(P/X_i) for every i), AFhalf (AF and wt > 2^(Lf-1)).
Mode B: Lf <= c (M = j-c), all j <= jmax(c) (3^j >= 2^(2j-c)); VIOL there + induction = Gamma-bound for Lf <= c.
Guards: PGSOUND (brute-force box: every no-gamma1 tuple satisfies PG exactly at every k, and is produced by mode A),
  PGMUT (a deliberately over-strong PG must FAIL on some brute-force tuple: the check has teeth),
  HANDSET (j=3,4 no-gamma1 sets equal the hand lists), XCHK (box-restricted noG1/AF counts equal dcr_a4 exp 20),
  PIN (9375=(1,2,2,2,2,2) AF wt 8 Lf 4), CAPHIT (exponent search cap), SPLIT (bitlen sum in {bl, bl+1}),
  BCONS (mode B noG1 set == mode A noG1 set restricted to Lf<=c, where both complete), BEMPTY (mode B at jmax(c)+1 has 0 leaves).
Pre-registered reading: haf_small_j.md s.4.
"""
import sys
import time
from itertools import combinations_with_replacement as cwr
from collections import Counter

T0 = time.time()
TOTAL = 55.0
ACAP = 5000
PBOX = {2: 400, 3: 80, 4: 34, 5: 20, 6: 15, 7: 10, 8: 8, 9: 7}
A4_NOG1 = {2: 1, 3: 2, 4: 11, 5: 23, 6: 38, 7: 81, 8: 92, 9: 96}
A4_AF = {2: 0, 3: 0, 4: 0, 5: 0, 6: 3, 7: 4, 8: 5, 9: 6}
HAND = {
    3: {(1, 2, 2), (1, 2, 3)},
    4: {(2, 2, 2, 2), (2, 2, 2, 3), (2, 2, 2, 4), (2, 2, 2, 5), (1, 1, 1, 2), (1, 2, 4, 4), (1, 2, 4, 5),
        (1, 2, 4, 6), (1, 2, 4, 7), (1, 3, 3, 3), (1, 3, 3, 4)},
}
BRUTE = {2: 60, 3: 36, 4: 22, 5: 15, 6: 11}

gfail = []


class Timeout(Exception):
    pass


class CapHit(Exception):
    pass


def wt(n):
    return bin(n).count("1")


def prodx(tup):
    p = 1
    for a in tup:
        p *= (1 << a) + 1
    return p


def no_g1(tup, P):
    j = len(tup)
    xs = [(1 << a) + 1 for a in tup]
    bl = P.bit_length()
    half = 1 << (j - 1)
    pr = [1] * half
    for mask in range(1, half):
        low = mask & -mask
        i = low.bit_length() - 1
        pr[mask] = pr[mask ^ low] * xs[i]
        q, rem = divmod(P, pr[mask])
        if rem:
            gfail.append(("SPLITdiv", tup))
            return False
        s = pr[mask].bit_length() + q.bit_length()
        if s == bl:
            continue
        if s == bl + 1:
            return False
        gfail.append(("SPLIT", tup, s, bl))
        return False
    return True


def pg_holds(tup, mut=False):
    """Exact PG at every k: (i) with the TRUE tail product, (ii) with the sorted bound used by the DFS.
    mut=True: deliberately over-strong mutant (sorted bound with a_{k+1} replaced by a_{k+1}+1); it is false
    in general (e.g. (1,2,4,7) at k=3) and must fail on some brute-force no-gamma1 tuple."""
    j = len(tup)
    for k in range(j):
        N = prodx(tup[:k])
        bl = N.bit_length()
        r = j - k
        a = tup[k] + (1 if mut else 0)
        if (1 << (bl + a * r)) > N * ((1 << a) + 1) ** r:
            return False
        if not mut:
            tail = prodx(tup[k:])
            at = sum(tup[k:])
            if (1 << (bl + at)) > N * tail:
                return False
    return True


def amax(N, Ak, alo, r, M):
    E = max(N.bit_length(), Ak + M)
    a = alo
    while True:
        if a > ACAP:
            raise CapHit
        if N * ((1 << a) + 1) ** r < (1 << (E + a * r)):
            return a - 1
        a += 1


def enumerate_j(j, M, deadline, leaf):
    """DFS over sorted tuples satisfying PG (+ m>=M filter). Calls leaf(tup, P, A)."""
    cnt = [0]

    def rec(k, tup, N, Ak, alast):
        r = j - k
        hi = amax(N, Ak, alast, r, M)
        for a in range(alast, hi + 1):
            X = (1 << a) + 1
            t2 = tup + (a,)
            if k + 1 == j:
                cnt[0] += 1
                if (cnt[0] & 1023) == 0 and time.time() > deadline:
                    raise Timeout
                leaf(t2, N * X, Ak + a)
            else:
                rec(k + 1, t2, N * X, Ak + a, a)

    rec(0, (), 1, 0, 1)
    return cnt[0]


def analyze(tup, P, A, st, store, j, lists, lfmax=None):
    L = P.bit_length() - 1
    m = L - A
    Lf = j - m
    w = wt(P)
    st["leaves"] += 1
    if lfmax is not None and Lf > lfmax:
        st["outLf"] += 1  # PG/M filter is necessary only; exact leaf filter here
        return
    if w > (1 << Lf):
        st["VIOLALL"] += 1
        if len(lists["violall"]) < 5:
            lists["violall"].append((tup, w, Lf))
    if m == 0:
        st["M0"] += 1
        return
    if not no_g1(tup, P):
        st["G1"] += 1
        return
    st["noG1"] += 1
    if store is not None:
        store.add(tup)
    if j >= 2 and tup[-2] <= PBOX.get(j, -1):
        st["xNoG1"] += 1
    st["amaxNoG1"] = max(st["amaxNoG1"], tup[-1])
    if w > (1 << Lf):
        st["VIOL"] += 1
        if len(lists["viol"]) < 10:
            lists["viol"].append((tup, w, Lf))
    ratio = (w, 1 << Lf)
    lists["topnog1"].append((w / (1 << Lf), tup, w, Lf))
    lists["topnog1"].sort(key=lambda t: -t[0])
    del lists["topnog1"][6:]
    hr = False
    for a in set(tup):
        if w <= wt(P // ((1 << a) + 1)):
            hr = True
            break
    if hr:
        return
    st["AF"] += 1
    if tup[-2] <= PBOX.get(j, -1):
        st["xAF"] += 1
    if w > (1 << (Lf - 1)):
        st["AFhalf"] += 1
        if len(lists["afhalf"]) < 10:
            lists["afhalf"].append((tup, w, Lf))
    if w == (1 << (Lf - 1)):
        st["AFtight"] += 1
    lists["af"].append((ratio[0] / ratio[1], tup, w, Lf))
    if len(lists["af"]) > 400:
        lists["af"].sort(key=lambda t: -t[0])
        del lists["af"][40:]


def newlists():
    return {"violall": [], "viol": [], "topnog1": [], "afhalf": [], "af": []}


def jmax_c(c):
    j = 1
    while 3 ** (j + 1) >= 2 ** (2 * (j + 1) - c):
        j += 1
    return j


def main():
    print("=== gamma_pg: exact no-gamma1 enumeration via Lemma PG (mode A: all tuples; mode B: Lf<=c) ===", flush=True)
    # ---- brute-force soundness of Lemma PG (independent of the DFS) ----
    brute = {}
    nmut = 0
    nb = 0
    for j, B in BRUTE.items():
        s = set()
        for tup in cwr(range(1, B + 1), j):
            P = prodx(tup)
            nb += 1
            if not no_g1(tup, P):
                continue
            s.add(tup)
            if not pg_holds(tup):
                gfail.append(("PGSOUND", tup))
            if not pg_holds(tup, mut=True):
                nmut += 1
        brute[j] = s
    if nmut == 0:
        gfail.append(("PGMUT", "over-strong PG never failed: check has no teeth"))
    print(f"BRUTE boxes {BRUTE} tuples={nb} noG1 per j={ {j: len(s) for j, s in brute.items()} } "
          f"PGMUT fails(expected>0)={nmut} t={time.time()-T0:.1f}s", flush=True)

    # ---- mode A ----
    complete_A = []
    storeA = {}
    afall = {}
    for j in range(2, 10):
        if time.time() - T0 > 30.0 and j >= 7:
            print(f"A j={j} SKIPPED (budget reserved for mode B)", flush=True)
            break
        st = Counter()
        st["amaxNoG1"] = 0
        lists = newlists()
        store = set()
        deadline = T0 + (30.0 if j >= 7 else 25.0)
        status = "COMPLETE"
        try:
            enumerate_j(j, 0, deadline, lambda t, P, A: analyze(t, P, A, st, store, j, lists))
        except Timeout:
            status = "PARTIAL(time)"
        except CapHit:
            status = "PARTIAL(cap)"
            gfail.append(("CAPHIT", "A", j))
        if status == "COMPLETE":
            complete_A.append(j)
            storeA[j] = store
            if j in A4_NOG1 and (st["xNoG1"] != A4_NOG1[j] or st["xAF"] != A4_AF[j]):
                gfail.append(("XCHK", j, st["xNoG1"], A4_NOG1[j], st["xAF"], A4_AF[j]))
            if j in HAND and store != HAND[j]:
                gfail.append(("HANDSET", j, sorted(store ^ HAND[j])[:6]))
            if j in brute and not brute[j] <= store:
                gfail.append(("PGSOUNDdfs", j, sorted(brute[j] - store)[:4]))
        lists["af"].sort(key=lambda t: -t[0])
        afall[j] = lists["af"]
        print(f"A j={j} {status} leaves={st['leaves']} M0={st['M0']} G1={st['G1']} noG1={st['noG1']} "
              f"amaxNoG1={st['amaxNoG1']} VIOL={st['VIOL']} VIOLALL={st['VIOLALL']} AF={st['AF']} "
              f"AFhalf={st['AFhalf']} AFtight={st['AFtight']} xNoG1={st['xNoG1']} xAF={st['xAF']} "
              f"t={time.time()-T0:.1f}s", flush=True)
        print(f"   top noG1 wt/2^Lf: {[(round(a, 4), b, c, d) for a, b, c, d in lists['topnog1']]}", flush=True)
        if st["AF"]:
            print(f"   AF (ratio,tup,wt,Lf) top{min(40, len(lists['af']))}: "
                  f"{[(round(a, 4), b, c, d) for a, b, c, d in lists['af'][:40]]}", flush=True)
        if lists["viol"] or lists["afhalf"] or lists["violall"]:
            print(f"   VIOL {lists['viol']} AFhalf {lists['afhalf']} VIOLALL {lists['violall']}", flush=True)
        if status != "COMPLETE":
            break
    if 6 in complete_A:
        pin = [x for x in afall[6] if x[1] == (1, 2, 2, 2, 2, 2)]
        if not pin or pin[0][2] != 8 or pin[0][3] != 4:
            gfail.append(("PIN9375", pin))

    # ---- mode B: Lf <= c ----
    for c in (4, 5, 6):
        jm = jmax_c(c)
        st_tot = Counter()
        allc = True
        rows = []
        for j in range(2, jm + 2):
            if time.time() - T0 > TOTAL - 1.0:
                allc = False
                rows.append((j, "SKIPPED"))
                break
            st = Counter()
            st["amaxNoG1"] = 0
            lists = newlists()
            store = set()
            status = "COMPLETE"
            try:
                enumerate_j(j, j - c, T0 + TOTAL - 1.0,
                            lambda t, P, A: analyze(t, P, A, st, store, j, lists, lfmax=c))
            except Timeout:
                status = "PARTIAL"
                allc = False
            except CapHit:
                status = "CAP"
                allc = False
                gfail.append(("CAPHIT", "B", c, j))
            # Lf<=c restriction (leaf filter is exact via M; also double-check)
            for t in store:
                P = prodx(t)
                if j - (P.bit_length() - 1 - sum(t)) > c:
                    gfail.append(("BFILT", c, t))
                    break
            if j == jm + 1 and status == "COMPLETE" and st["leaves"] != 0:
                gfail.append(("BEMPTY", c, j, st["leaves"]))
            if status == "COMPLETE" and j in storeA:
                ref = {t for t in storeA[j] if j - (prodx(t).bit_length() - 1 - sum(t)) <= c}
                if ref != store:
                    gfail.append(("BCONS", c, j, sorted(ref ^ store)[:4]))
            st_tot.update({k: v for k, v in st.items() if k != "amaxNoG1"})
            rows.append((j, status, st["leaves"], st["outLf"], st["noG1"], st["VIOL"], st["AF"], st["AFhalf"],
                         round(lists["topnog1"][0][0], 4) if lists["topnog1"] else None))
            if lists["viol"] or lists["afhalf"]:
                print(f"   B c={c} j={j} VIOL {lists['viol']} AFhalf {lists['afhalf']}", flush=True)
            if status != "COMPLETE":
                break
        print(f"B c={c} jmax={jm} {'COMPLETE' if allc else 'PARTIAL'} totals leaves={st_tot['leaves']} "
              f"noG1={st_tot['noG1']} VIOL={st_tot['VIOL']} AF={st_tot['AF']} AFhalf={st_tot['AFhalf']} "
              f"t={time.time()-T0:.1f}s", flush=True)
        print(f"   rows (j,status,leaves,outLf,noG1,VIOL,AF,AFhalf,max wt/2^Lf): {rows}", flush=True)
    ok = not gfail
    print(f"GUARDS {'PASS' if ok else 'FAIL ' + str(gfail[:5]) + ' n=' + str(len(gfail))} "
          f"completeA={complete_A}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except MemoryError:
        print("ERROR MemoryError", flush=True)
    except Exception as e:  # noqa
        print(f"ERROR {type(e).__name__}: {e}", flush=True)
    print(f"DONE t={time.time()-T0:.1f}s. Exact iff GUARDS PASS (per COMPLETE row). Finite computation; "
          "general Gamma-bound / H-AF / AX-IC-0008 not proved by this.", flush=True)
    sys.exit(0)
