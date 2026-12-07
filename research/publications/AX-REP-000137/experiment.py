#!/usr/bin/env python3
"""
borrow_mdp.py  (task 319; EXPLORATORY; self-contained, offline, pure Python, standard library only)

Where is the gap between the certified typical rate 1.359338 (Prop A, exp 127) and the empirical slope ~1.28 of
B(n) = Campbell's {1,2}-complexity?  Three diagnostics plus one certificate.

Step-wise spine actions.  A step (a, c) writes m = a*m' + c with a in {2,3}, 0 <= c <= CMAX, c = m mod a (mod a),
m' = (m - c)/a >= 1; formula (x*A)+C costs w(a,c) = B(a) + B(c)[c>0].  "Canonical" = c < a.  c >= a is a BORROW
(m' = floor(m/a) - t).  In the {1,2} model B(1) = B(2) = 1, so the borrow c = 2 for a = 2 costs the same as c = 1.

PART I  (certificate; rigorous modulo the proof of notes/adaptive_upper.md section 2b, which transfers verbatim:
         M_i := a_i, Haar measure on Z_2 x Z_3, conditional uniformity of the fresh layer, stopped Azuma, cylinder
         counting; borrows only shift the residue: next state = ((s - c)/a mod L/a) + (L/a) u, u cond. uniform).
  Exact integer Bellman certificate (lam, H) for the step-wise MDP on Z/L:
     for every s some action (a,c) admissible at s has  w(a,c) - lam*p_a/Q + mean_u H(next)/D <= H(s)/D.
  Variants: canonical (c < a) and borrow (c <= CMAX).  Policy used in E7/E8 = FIRST exactly-feasible action.
PART II (oracle, descriptive): full-information spine cost f(n) = min over step chains down to m <= NMAX, plus B(m)
  exactly; computed by exact DP over the reachable quotients floor(n/P) - j.  This is the L -> infinity limit
  of the step-wise MDP class.  Variants V0 canonical {2,3}, V1 borrow {2,3}, V2 borrow {2,3,5} (small k only).
PART III (small n, exact): bounded-constant spine cost S(n) (a, c <= 24, quotient base <= 24) versus exact B(n),
  n <= NMAX.  Growth of S - B with bit length measures how much optimal formulas use two large subtrees.

Exactness checks (any failure => checks_passed False):
  E1 hand values of B; E2 random sub-additivity / multiplicativity of the table;
  E4 every step (a,c): B(a m + c) <= w(a,c) + B(m) for a m + c <= NMAX;
  E5 exact log2 lower bounds p_a with 2^p_a <= a^Q;
  E6 exact integer certificate at every state;
  E7 the exact policy on every n in (NB, NMAX] yields a chain re-evaluating to n with cost >= B(n);
  X2 every oracle value is rebuilt as an explicit chain that re-evaluates to n with the same cost;
  X3 dominance per sample: V1 <= V0 <= base-6 (Steinerberger-Shriver rules) policy cost; V2 <= V1;
  X4 S(n) >= B(n) for all n <= NMAX (soundness), and S chains re-evaluate.
"""
import math
import random
import time

T0 = time.time()
TBUDGET = 720.0
NMAX = 8192
CMAX = 12
D = 10 ** 6
Q = 1 << 16
TAU = 0.5
INF = 10 ** 9
NB = 64                    # policy runs stop at n <= NB (then exact B)


def say(*a):
    print(*a, flush=True)


def left():
    return TBUDGET - (time.time() - T0)


def exact_table(N):
    c = [INF] * (N + 1)
    c[1] = 1
    c[2] = 1
    divs = [[] for _ in range(N + 1)]
    a = 2
    while a * a <= N:
        for m in range(a * a, N + 1, a):
            divs[m].append(a)
        a += 1
    for n in range(3, N + 1):
        best = min(c[i] + c[n - i] for i in range(1, n // 2 + 1))
        for d in divs[n]:
            v = c[d] + c[n // d]
            if v < best:
                best = v
        c[n] = best
    return c


def log2_lower(M):
    return (M ** Q).bit_length() - 1


def wcost(cc, a, c):
    return cc[a] + (cc[c] if c > 0 else 0)


# ---------------------------------------------------------------- PART I: step-wise MDP
def build_actions(L, cc, avals, cmax, canon):
    acts = []
    for s in range(L):
        lst = []
        for a in avals:
            stride = L // a
            c = s % a
            while c <= cmax and not (canon and c >= a):
                lst.append((a, c, wcost(cc, a, c), ((s - c) // a) % stride))
                c += a
        acts.append(lst)
    return acts


def bellman(L, avals, acts, lam, h):
    means = {a: [sum(h[q::L // a]) / a for q in range(L // a)] for a in avals}
    off = {a: lam * math.log2(a) for a in avals}
    Th = [0.0] * L
    for s in range(L):
        best = INF
        for a, c, w, q in acts[s]:
            v = w - off[a] + means[a][q]
            if v < best:
                best = v
        Th[s] = best
    return Th


def rvi_sign(L, avals, acts, lam, h, iters=600, tol=1e-9, deadline=None):
    lo = hi = 0.0
    for _ in range(iters):
        Th = bellman(L, avals, acts, lam, h)
        diff = [Th[s] - h[s] for s in range(L)]
        lo, hi = min(diff), max(diff)
        if lo > tol:
            return 1, h, lo, hi
        if hi < -tol:
            return -1, h, lo, hi
        nh = [h[s] + TAU * diff[s] for s in range(L)]
        base = nh[0]
        h = [v - base for v in nh]
        if hi - lo < 1e-11:
            break
        if deadline is not None and time.time() > deadline:
            break
    return 0, h, lo, hi


def exact_certificate(L, avals, acts, lam_num, H, pA):
    """returns the first-feasible exact policy (list of (a,c)) or None."""
    S = {a: [sum(H[q::L // a]) for q in range(L // a)] for a in avals}
    pol = [None] * L
    for s in range(L):
        Hs = Q * H[s]
        for a, c, w, q in acts[s]:
            if Q * a * D * w - a * lam_num * pA[a] + Q * S[a][q] <= a * Hs:
                pol[s] = (a, c)
                break
        if pol[s] is None:
            return None
    return pol


def run_policy(n, L, pol, cc):
    cost = 0
    steps = []
    while n > NB:
        a, c = pol[n % L]
        if (n - c) % a or (n - c) // a < 1:
            return None
        cost += wcost(cc, a, c)
        steps.append((a, c))
        n = (n - c) // a
    return cost, steps, n


def certify(L, cc, avals, canon, pA, rng, tag, per_l):
    acts = build_actions(L, cc, avals, CMAX, canon)
    lo_l, hi_l = 1.0, 1.5
    h = [0.0] * L
    hfeas = None
    deadline = min(time.time() + per_l, T0 + TBUDGET - 60)
    for it in range(30):
        if time.time() > deadline and hfeas is not None:
            say(f"[{tag} L={L}] budget reached after {it} bisection steps")
            break
        mid = (lo_l + hi_l) / 2
        sgn, h2, glo, ghi = rvi_sign(L, avals, acts, mid, h, deadline=deadline + 20)
        if sgn == 1:
            lo_l = mid
        elif sgn == -1:
            hi_l = mid
            hfeas = h2
        else:
            say(f"[{tag} L={L}] undecided at lam={mid:.6f} gap=({glo:.2e},{ghi:.2e})")
            break
        h = h2
        if hi_l - lo_l < 1e-5:
            break
    if hfeas is None:
        sgn, h2, glo, ghi = rvi_sign(L, avals, acts, hi_l, h, deadline=time.time() + 30)
        if sgn == -1:
            hfeas = h2
    if hfeas is None:
        say(f"[{tag} L={L}] no feasible potential; E6 FAIL")
        return False, None
    H = [round(v * D) for v in hfeas]
    pol, cert, slack = None, None, 20
    for _ in range(8):
        lam_num = math.ceil(hi_l * D) + slack
        pol = exact_certificate(L, avals, acts, lam_num, H, pA)
        if pol is not None:
            cert = lam_num
            break
        slack *= 4
    if cert is None:
        say(f"[{tag} L={L}] MDP ratio in ({lo_l:.6f},{hi_l:.6f}]  E6 exact certificate FAIL")
        return False, None
    say(f"[{tag} L={L}] MDP ratio in ({lo_l:.6f},{hi_l:.6f}]  E6 exact certificate PASS "
        f"lam_cert={cert}/{D}  t={time.time() - T0:.1f}s")
    e7 = True
    for n in range(NB + 1, NMAX + 1):
        r = run_policy(n, L, pol, cc)
        if r is None:
            e7 = False
            break
        cost, steps, q = r
        v = q
        for a, c in reversed(steps):
            v = a * v + c
        if v != n or cost + cc[q] < cc[n]:
            e7 = False
            break
    say(f"[{tag} L={L}] E7 exact-policy chains on ({NB},{NMAX}]: {'PASS' if e7 else 'FAIL'}")
    rs, nb = [], 0
    for _ in range(150):
        n = rng.getrandbits(6000) | (1 << 5999)
        cost, steps, q = run_policy(n, L, pol, cc)
        nb += sum(1 for a, c in steps if c >= a)
        rs.append((cost + cc[q]) / math.log2(n))
    say(f"[{tag} L={L}] E8 MC 6000-bit: mean {sum(rs) / len(rs):.5f} min {min(rs):.5f} max {max(rs):.5f}; "
        f"borrow steps per sample {nb / len(rs):.1f}")
    use = {}
    for s in range(L):
        use[pol[s]] = use.get(pol[s], 0) + 1
    say(f"[{tag} L={L}] action usage (state count): {sorted(use.items(), key=lambda t: -t[1])[:10]}")
    return e7, cert


# ---------------------------------------------------------------- PART II: full-information oracle
def oracle(n, cc, avals, cmax, canon):
    states = {n}
    stack = [n]
    succ = {}
    while stack:
        m = stack.pop()
        if m <= NMAX:
            continue
        lst = []
        for a in avals:
            c = m % a
            while c <= cmax and not (canon and c >= a):
                mp = (m - c) // a
                if mp >= 1:
                    lst.append((wcost(cc, a, c), a, c, mp))
                    if mp not in states:
                        states.add(mp)
                        stack.append(mp)
                c += a
        succ[m] = lst
    f = {}
    arg = {}
    for m in sorted(states):
        if m <= NMAX:
            f[m] = cc[m]
            continue
        best, ba = INF, None
        for w, a, c, mp in succ[m]:
            v = w + f[mp]
            if v < best:
                best, ba = v, (a, c, mp)
        f[m] = best
        arg[m] = ba
    steps, m, cost = [], n, 0
    while m > NMAX:
        a, c, mp = arg[m]
        steps.append((a, c))
        cost += wcost(cc, a, c)
        m = mp
    cost += cc[m]
    v = m
    for a, c in reversed(steps):
        v = a * v + c
    return f[n], (v == n and cost == f[n]), len(states)


def base6_policy(n, cc):
    M6 = (3, 3, 2, 3, 2, 2)
    cost = 0
    while n > NMAX:
        a = M6[n % 6]
        c = n % a
        cost += wcost(cc, a, c)
        n //= a
    return cost + cc[n]


# ---------------------------------------------------------------- PART III: bounded-constant spines, small n
def spine_small(cc, amax, cmax, base, avals=None, canon=False):
    S = [INF] * (NMAX + 1)
    arg = [None] * (NMAX + 1)
    for n in range(1, NMAX + 1):
        if n <= base:
            S[n] = cc[n]
            continue
        best, ba = INF, None
        for a in (avals if avals else range(2, amax + 1)):
            c = n % a
            while c <= cmax and not (canon and c >= a):
                mp = (n - c) // a
                if mp >= 1:
                    v = wcost(cc, a, c) + S[mp]
                    if v < best:
                        best, ba = v, (a, c, mp)
                c += a
        S[n] = best
        arg[n] = ba
    return S, arg


def main():
    ok = True
    rng = random.Random(319)
    say(f"NMAX={NMAX} CMAX={CMAX} NB={NB} D={D} Q={Q} TBUDGET={TBUDGET}")
    cc = exact_table(NMAX)
    hand = {1: 1, 2: 1, 3: 2, 4: 2, 5: 3, 6: 3, 7: 4, 8: 3, 9: 4, 10: 4, 11: 5, 12: 4}
    e1 = all(cc[k] == v for k, v in hand.items()) and all(cc[1 << j] == j for j in range(1, 14))
    e2 = True
    for _ in range(100000):
        x = rng.randint(1, NMAX - 1)
        y = rng.randint(1, NMAX - x)
        if cc[x + y] > cc[x] + cc[y] or (x * y <= NMAX and cc[x * y] > cc[x] + cc[y]):
            e2 = False
    e4 = True
    for a in (2, 3, 5):
        for c in range(CMAX + 1):
            for m in range(1, (NMAX - c) // a + 1):
                if cc[a * m + c] > wcost(cc, a, c) + cc[m]:
                    e4 = False
    pA = {a: log2_lower(a) for a in (2, 3, 5)}
    e5 = all((1 << pA[a]) <= a ** Q < (1 << (pA[a] + 1)) for a in pA)
    say(f"E1 {'PASS' if e1 else 'FAIL'}  E2 {'PASS' if e2 else 'FAIL'}  E4 {'PASS' if e4 else 'FAIL'}  "
        f"E5 {'PASS' if e5 else 'FAIL'}  t={time.time() - T0:.1f}s")
    ok &= e1 and e2 and e4 and e5

    # ---- PART III first (cheap, exact)
    S, Sarg = spine_small(cc, 24, 24, 24)
    S23, _ = spine_small(cc, 3, CMAX, 24, avals=(2, 3))
    S23c, _ = spine_small(cc, 3, CMAX, 24, avals=(2, 3), canon=True)
    x4 = all(S[n] >= cc[n] and S23[n] >= S[n] and S23c[n] >= S23[n] for n in range(1, NMAX + 1))
    for n in range(25, NMAX + 1, 97):
        steps, m, cost = [], n, 0
        while m > 24:
            a, c, mp = Sarg[m]
            steps.append((a, c))
            cost += wcost(cc, a, c)
            m = mp
        cost += cc[m]
        v = m
        for a, c in reversed(steps):
            v = a * v + c
        if v != n or cost != S[n]:
            x4 = False
    ok &= x4
    say(f"X4 spine soundness/reconstruction: {'PASS' if x4 else 'FAIL'}")
    say("PART III  k | mean B | mean S(a,c<=24) | mean S23(borrow) | mean S23(canon) | frac S==B | "
        "frac S23==B")
    prevB = None
    for k in range(6, 14):
        ns = range(1 << (k - 1), 1 << k)
        mB = sum(cc[n] for n in ns) / len(ns)
        mS = sum(S[n] for n in ns) / len(ns)
        m23 = sum(S23[n] for n in ns) / len(ns)
        m23c = sum(S23c[n] for n in ns) / len(ns)
        fz = sum(1 for n in ns if S[n] == cc[n]) / len(ns)
        fz23 = sum(1 for n in ns if S23[n] == cc[n]) / len(ns)
        inc = "" if prevB is None else f" | dB {mB - prevB[0]:.4f} dS {mS - prevB[1]:.4f} dS23 {m23 - prevB[2]:.4f}" \
                                        f" dS23c {m23c - prevB[3]:.4f}"
        say(f"  {k:2d} | {mB:.4f} | {mS:.4f} | {m23:.4f} | {m23c:.4f} | {fz:.4f} | {fz23:.4f}{inc}")
        prevB = (mB, mS, m23, m23c)

    # ---- PART II oracle (run before PART I; capped at 300 s)
    say("PART II  full-information spine oracle (V0 canon {2,3}; V1 borrow {2,3}, c<=12; V2 borrow {2,3,5})")
    plan2 = [(64, 30, True), (128, 16, True), (256, 8, False), (384, 4, False)]
    res = {}
    x2 = x3 = True
    t2end = time.time() + 260.0
    for k, cnt, do5 in plan2:
        rows = []
        for i in range(cnt):
            if time.time() > t2end or left() < 25:
                break
            n = rng.getrandbits(k) | (1 << (k - 1))
            f0, ok0, s0 = oracle(n, cc, (2, 3), CMAX, True)
            f1, ok1, s1 = oracle(n, cc, (2, 3), CMAX, False)
            b6 = base6_policy(n, cc)
            f2 = None
            if do5 and (k == 64 or i < 3) and t2end - time.time() > 120:
                f2, ok2, _ = oracle(n, cc, (2, 3, 5), CMAX, False)
                x2 &= ok2
                x3 &= f2 <= f1
            x2 &= ok0 and ok1
            x3 &= f1 <= f0 <= b6
            rows.append((math.log2(n), f0, f1, b6, f2, s1))
        if rows:
            res[k] = rows
            lg = sum(r[0] for r in rows) / len(rows)
            v2 = [r for r in rows if r[4] is not None]
            say(f"  k={k} samples={len(rows)} mean log2n={lg:.2f}  V0/lg={sum(r[1] for r in rows) / len(rows) / lg:.4f}"
                f"  V1/lg={sum(r[2] for r in rows) / len(rows) / lg:.4f}"
                f"  base6/lg={sum(r[3] for r in rows) / len(rows) / lg:.4f}"
                f"  V1-V2 mean (n={len(v2)})={sum(r[2] - r[4] for r in v2) / max(1, len(v2)):.3f}"
                f"  max states={max(r[5] for r in rows)}  t={time.time() - T0:.1f}s")
    ok &= x2 and x3
    say(f"X2 oracle chain reconstruction: {'PASS' if x2 else 'FAIL'};  X3 dominance V2<=V1<=V0<=base6: "
        f"{'PASS' if x3 else 'FAIL'}")
    ks = sorted(res)

    def stats(rows, j):
        xs = [r[j] for r in rows]
        mu = sum(xs) / len(xs)
        var = sum((x - mu) ** 2 for x in xs) / max(1, len(xs) - 1)
        return mu, var / len(xs), sum(r[0] for r in rows) / len(rows)

    for j, name in ((1, "V0 canon"), (2, "V1 borrow"), (3, "base6")):
        out = []
        for k1, k2 in zip(ks, ks[1:]):
            m1, v1, l1 = stats(res[k1], j)
            m2, v2, l2 = stats(res[k2], j)
            out.append(f"[{k1}->{k2}] {(m2 - m1) / (l2 - l1):.4f}+-{math.sqrt(v1 + v2) / (l2 - l1):.4f}")
        say(f"ORACLE slope {name}: " + "  ".join(out))

    # ---- PART I certificates (after the oracle; largest L last, skipped if time is short)
    cert_rows = []
    plan = [("canon", 3456, 40.0), ("borrow", 3456, 60.0), ("borrow", 20736, 110.0), ("borrow", 62208, 160.0)]
    for tag, L, per_l in plan:
        if left() < per_l + 60:
            say(f"[skip] {tag} L={L}: time budget")
            continue
        e7, cert = certify(L, cc, (2, 3), tag == "canon", pA, rng, tag, per_l)
        if cert is None or not e7:
            ok = False
        else:
            cert_rows.append((tag, L, cert / D))
    say(f"[certificates] {cert_rows}")
    say(f"SUMMARY checks_passed={ok} certified={cert_rows} elapsed={time.time() - T0:.1f}s")


if __name__ == "__main__":
    main()
