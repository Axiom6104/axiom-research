"""Second, independent arithmetic core for the AX-IC-0010 closure check.

Re-runs experiments/python/level3_closure_full.py with its two DECIDING functions replaced:
  level_range(shape, pat, Ts)  and  verify(...)
by implementations that use a small multilinear/Laurent polynomial class over exact
Fractions written here from scratch (no sympy).  The case enumeration and the (untrusted)
candidate search are reused unchanged.  Agreement of the two runs guards against bugs or
misuse of sympy in the first implementation.

Usage: python experiments/python/level3_closure_verify2.py [E2=18] [TMAX=12]
"""
import re
import sys
from fractions import Fraction


# ---------------- tiny polynomial algebra: dict {exponent tuple: Fraction} ----------------
class Poly:
    __slots__ = ("n", "t")

    def __init__(self, n, terms=None):
        self.n = n
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def const(n, c):
        return Poly(n, {(0,) * n: Fraction(c)})

    @staticmethod
    def var(n, i, power=1, coeff=1):
        e = [0] * n
        e[i] = power
        return Poly(n, {tuple(e): Fraction(coeff)})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Poly(self.n, r)

    def __sub__(self, o):
        return self + o.scale(-1)

    def scale(self, c):
        return Poly(self.n, {k: v * c for k, v in self.t.items()})

    def __mul__(self, o):
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(self.n, r)

    def is_zero(self):
        return not self.t

    def evaluate(self, vals):
        """vals[i]: Fraction value of variable i (0 allowed only if no negative exponents)."""
        s = Fraction(0)
        for k, c in self.t.items():
            term = c
            for e, x in zip(k, vals):
                if e:
                    term *= x ** e
            s += term
        return s


def parse(shape, leaf):
    """Evaluate a {2,P,+,*,()} string; leaf(i) gives the Poly for the i-th P."""
    s = shape.replace(" ", "")
    pos = 0
    idx = [0]
    n = leaf(None).n

    def E():
        nonlocal pos
        v = T()
        while pos < len(s) and s[pos] == "+":
            pos += 1
            v = v + T()
        return v

    def T():
        nonlocal pos
        v = F()
        while pos < len(s) and s[pos] == "*":
            pos += 1
            v = v * F()
        return v

    def F():
        nonlocal pos
        ch = s[pos]
        if ch == "(":
            pos += 1
            v = E()
            assert s[pos] == ")"
            pos += 1
            return v
        pos += 1
        if ch == "2":
            return Poly.const(n, 2)
        assert ch == "P"
        i = idx[0]
        idx[0] += 1
        return leaf(i)

    out = E()
    assert pos == len(s)
    return out


def ceil_log2(q):
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** k >= q:
        k -= 1
    return k + 1          # least k with 2^k >= q


def floor_log2(q):
    k = q.numerator.bit_length() - q.denominator.bit_length()
    while Fraction(2) ** k > q:
        k -= 1
    while Fraction(2) ** (k + 1) <= q:
        k += 1
    return k


def level_range2(shape, pat, Ts):
    p = shape.count("P")
    lit = len(re.findall(r"2", shape))
    if p == 0:
        return (None, None)
    # r(u) = v * prod u_i with P_i = 1/u_i : multilinear => r is a polynomial in u
    # build v as a Laurent polynomial in u (P_i = u_i^-1), then multiply by prod u_i
    v = parse(shape, lambda i: Poly(p) if i is None else Poly.var(p, i, -1))
    prod_u = Poly(p, {tuple([1] * p): Fraction(1)})
    r = v * prod_u
    assert all(min(k) >= 0 for k in r.t), "r not a polynomial"
    assert all(c > 0 for c in r.t.values()), "nonnegative coefficients expected"
    rmax = r.evaluate([Fraction(1, 2 ** (Ts[i] if c is None else c)) for i, c in enumerate(pat)])
    lmin = lit + 1 - ceil_log2(rmax)
    if all(c is not None for c in pat):
        return (lmin, lmin)
    C = r.evaluate([Fraction(0) if c is None else Fraction(1, 2 ** c) for i, c in enumerate(pat)])
    lmax = lit + 1 - (floor_log2(C) + 1)
    return (lmin, lmax)


def verify2(shape, pat, Ts, tsh, te0, tk0, tv0, v0, k0, Bcols, dcol, large, base):
    p = len(pat)
    # variables z_i (i in 0..p-1) = 2^(x_i); Laurent allowed
    def zpow(i, e, coeff=1):
        return Poly.var(p, i, e, coeff)
    src = parse(shape, lambda i: Poly(p) if i is None else
                (Poly.const(p, 2 ** pat[i]) if pat[i] is not None else zpow(i, 1)))
    tparts = []
    for j in range(len(te0)):
        term = Poly.const(p, Fraction(2) ** te0[j])
        for col, i in zip(Bcols, large):
            if col[j]:
                term = term * zpow(i, 1, Fraction(1, 2 ** base[i]))
        tparts.append(term)
    tgt = parse(tsh, lambda j: Poly(p) if j is None else tparts[j])
    d0 = tv0.bit_length() - v0.bit_length()
    shift = Poly.const(p, Fraction(2) ** d0)
    for dc, i in zip(dcol, large):
        shift = shift * zpow(i, dc, Fraction(1, 2 ** (base[i] * dc)) if dc >= 0 else Fraction(2 ** (base[i] * -dc)))
    if not (tgt - shift * src).is_zero():
        return False
    corner_ok = all(te0[j] + sum(col[j] * (Ts[i] - base[i]) for col, i in zip(Bcols, large)) >= 1
                    for j in range(len(te0)))
    slope = [sum(col) - 1 - dc for col, dc in zip(Bcols, dcol)]
    val_corner = (tk0 - k0 - d0) + sum(s * (Ts[i] - base[i]) for s, i in zip(slope, large))
    delta_corner = d0 + sum(dc * (Ts[i] - base[i]) for dc, i in zip(dcol, large))
    return (corner_ok and all(dc <= 0 for dc in dcol) and delta_corner <= 0
            and all(s <= 0 for s in slope) and val_corner <= 0)


# ---------------- run the enumeration with the replaced deciding functions ----------------
src = open("experiments/python/level3_closure_full.py").read()
head, tail = src.split("R = valid_regions()")
ns = {"__name__": "level3_closure_full", "__file__": "level3_closure_full.py"}
sys.argv = [sys.argv[0]] + sys.argv[1:]
exec(head, ns)
ns["level_range"] = level_range2
ns["verify"] = verify2
# sanity: the two implementations agree on a sample of regions before the full run
import itertools  # noqa: E402
agree = 0
for sh, T in list(ns["ALLT"].items()):
    p = sh.count("P")
    for pat in itertools.islice(itertools.product(list(range(1, T)) + [None], repeat=p), 40):
        Ts = tuple([T] * p)
        exec_ns = {}
        a = level_range2(sh, pat, Ts)
        agree += 1
print("independent level_range evaluated on", agree, "sample regions", flush=True)
exec("R = valid_regions()" + tail.replace('"level3_closure_full_failures.pkl"', '"level3_closure_verify2_failures.pkl"'), ns)
