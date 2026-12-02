"""For each level-3 shape (AX-IC-0010), find which exponent tuples give an expression
certifying level <= 3, i.e. k - M(v) <= 3 with k = number of twos and v the value.
Each P is 2^e with e >= 1.  Exponents range over 1..EMAX.  Exact integer arithmetic.

Usage: python experiments/python/level3_constraints.py [EMAX]
"""
import itertools
import re
import sys

SHAPES = ["2+P*(2+P*(2+P))", "(2+P)*(2+P*(2+P))", "2+P*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)",
          "(2+P)*(2+P*(2+P)*(2+P))", "(2+P)*(2+P)*(2+P*(2+P))", "(2+P)*(2+P*(2+P*(2+P)))",
          "2+P*(2+P)*(2+P*(2+P))", "(2+P*(2+P))*(2+P*(2+P))", "(2+P)*(2+P)+2",
          "((2+P)*(2+P)+2)*(2+P)", "(2+P)*(2+P*(2+P))+2", "2+P*(2+P)*(2+P)*(2+P)",
          "(2+P)*(2+P)*(2+P)*(2+P)", "(2+P)*(2+P)*(2+P)+2"]
EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
M = lambda v: (v - 1).bit_length() - 1  # noqa: E731

for sh in SHAPES:
    npar = sh.count("P")
    lit = len(re.findall(r"2", sh))
    tmpl = sh
    for i in range(npar):
        tmpl = tmpl.replace("P", f"(2**e[{i}])", 1)
    ok = tot = 0
    bad = []
    for e in itertools.product(range(1, EMAX + 1), repeat=npar):
        v = eval(tmpl)
        k = lit + sum(e)
        tot += 1
        if k - M(v) <= 3:
            ok += 1
        elif len(bad) < 4:
            bad.append((e, k - M(v)))
    print(f"{sh:28s} params={npar} valid {ok}/{tot}" + ("" if ok == tot else f"  e.g. invalid {bad}"))
