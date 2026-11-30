"""Generate proofs/lean/AxiomIC/Two/SumCases.lean: one Lean proof of `SumOK (p^r) (c*r)` per
(p, r) in {3}x[1..9] and {5}x[1..5].

The generator only *writes* proof scripts; Lean checks them.  A mistake here can only
make the build fail, never make a false statement pass.

Usage: python scripts/gen_lean_sumcases.py > proofs/lean/AxiomIC/Two/SumCases.lean
"""

import sys

CASES = [(3, 2, r) for r in range(1, 10)] + [(5, 3, r) for r in range(1, 6)]
FUEL = 40  # wtF fuel; all weights computed are of numbers < 2^40


def bitlen(n):
    return n.bit_length()


UNCOND = False


def gen_instance(p, c, r):
    q = p ** r
    R = c * r
    K = bitlen(q) - 1
    Ymax = 2 ** R // q
    qe = f"{p} ^ {r}"
    Re = f"({c} * {r})"
    name = f"sumU_{p}_{r}" if UNCOND else f"sum_{p}_{r}"
    L = []
    hyps = "" if UNCOND else " (h2 : ZhangCor2) (h4 : ZhangCor4)"
    L.append(f"theorem {name}{hyps} : SumOK ({qe}) {Re} := by")
    L.append("  intro s hs x y hxe hye hy2 hyx hxy hc")
    L.append("  have hyq := y_bound hxe hye hy2 hyx hxy hc")
    L.append("  have hx2 : 2 ≤ x := le_trans hy2 hyx")
    L.append(f"  have hY : y ≤ {Ymax} := by")
    L.append("    by_contra hcon")
    L.append(f"    have h1 : ({Ymax} + 1) * {qe} ≤ y * {qe} := Nat.mul_le_mul (by omega) le_rfl")
    L.append(f"    have h3 : 2 ^ {Re} < ({Ymax} + 1) * {qe} := by norm_num")
    L.append("    omega")
    ys = list(range(2, Ymax + 1, 2))
    if not ys:
        L.append("  omega")
        return "\n".join(L), []
    if len(ys) == 1:
        L.append(f"  obtain rfl : y = {ys[0]} := by omega")
    else:
        disj = " ∨ ".join(f"y = {y}" for y in ys)
        pats = " | ".join("rfl" for _ in ys)
        L.append(f"  rcases (show {disj} by omega) with {pats}")
    report = []
    for y in ys:
        assert y + 2 * 2 ** K < 2 * q, (p, r, y)
        k = bitlen(y - 1) - 1          # 2^k < y
        cy = k + 1                      # lower bound C2 y >= cy
        Lb = R - 1 - cy - K
        ind = "  · " if len(ys) > 1 else "  "
        sub = "    " if len(ys) > 1 else "  "
        L.append(f"{ind}-- y = {y}: C2 y ≥ {cy}, level bound Lb = {Lb}")
        L.append(f"{sub}have hcy : {cy} ≤ C2 {y} := C2_ge_of_lt (k := {k}) (by norm_num) (by norm_num) (by norm_num)")
        L.append(f"{sub}have hlow : 2 ^ (s + {K}) < x := x_range (q := {qe}) (K := {K}) hs (by norm_num) (by norm_num) hxy")
        if Lb <= 0:
            L.append(f"{sub}exact close0 hxe hx2 hlow (by omega)")
            report.append((y, Lb, None))
            continue
        need = {1: 3, 2: 5}[Lb]
        j = (y & -y).bit_length() - 1
        assert y == 2 ** j, "weight step implemented only for y a power of 2"
        wq = bin(q - 1).count("1")
        assert wq >= need
        L.append(f"{sub}have hw : {need} ≤ wt x := by")
        lemma = f"wt_lower (q := {qe}) (j := {j}) (by norm_num)"
        wcheck = f"(by rw [wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide)"
        if j == 1:
            L.append(f"{sub}  exact le_trans {wcheck} ({lemma} hs (by simpa using hxy))")
        else:
            assert j == 2
            xs1 = 2 * q - 4
            assert bin(xs1).count("1") >= need
            L.append(f"{sub}  rcases Nat.lt_or_ge s 2 with hs1 | hs2")
            L.append(f"{sub}  · have hs' : s = 1 := by omega")
            L.append(f"{sub}    subst hs'")
            L.append(f"{sub}    have hx' : x = {xs1} := by norm_num at hxy; omega")
            L.append(f"{sub}    rw [hx', wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide")
            L.append(f"{sub}  · exact le_trans {wcheck} ({lemma} hs2 (by simpa using hxy))")
        if UNCOND and Lb == 2:
            # s = 1: x = 2q - 2 is a specific number with a generated lower bound;
            # s >= 2: close2_s2 (uses only (F1) and Corollary 2).
            assert y == 2
            N = 2 * (q - 1)
            L.pop()  # drop the generic weight block header line added above
            while not L[-1].lstrip().startswith("have hlow"):
                L.pop()
            L.append(f"{sub}rcases Nat.lt_or_ge s 2 with hs1 | hs2")
            L.append(f"{sub}· have hs' : s = 1 := by omega")
            L.append(f"{sub}  subst hs'")
            L.append(f"{sub}  have hx' : x = {N} := by norm_num at hxy; omega")
            L.append(f"{sub}  subst hx'")
            L.append(f"{sub}  have := lb_{N}")
            L.append(f"{sub}  omega")
            L.append(f"{sub}· exact close2_s2 (q := {qe}) (K := {K}) hs2 (by norm_num) (by norm_num) (by norm_num)")
            L.append(f"{sub}    (by rw [wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide) (by simpa using hxy) (by omega)")
        else:
            if UNCOND:
                closer = "close1 zhangCor2_holds"
            else:
                closer = "close1 h2" if Lb == 1 else "close2 h4"
            L.append(f"{sub}exact {closer} hxe hx2 hlow hw (by omega)")
        report.append((y, Lb, need))
    return "\n".join(L), report


def main():
    global UNCOND
    UNCOND = "--unconditional" in sys.argv
    out = ['/-',
           'Axiom Research — AX-IC-0004: the sum cases, one theorem per (p, r)'
           + (' (UNCONDITIONAL: uses only (F1) and the proved Corollary 2).' if UNCOND else '.'),
           'GENERATED by scripts/gen_lean_sumcases.py' + (' --unconditional' if UNCOND else '') + ' — do not edit by hand.',
           'Each proof is checked by Lean; the generator is untrusted.',
           '-/',
           'import AxiomIC.Two.SpecificBounds' if UNCOND else 'import AxiomIC.Two.Induction',
           '',
           'namespace AxiomIC.Two',
           '',
           'set_option linter.unusedVariables false',
           '']
    for p, c, r in CASES:
        body, _ = gen_instance(p, c, r)
        out.append(body)
        out.append("")
    out.append("end AxiomIC.Two")
    print("\n".join(out))


if __name__ == "__main__":
    main()
