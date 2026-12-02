"""Generate proofs/lean/AxiomIC/Two/SpecificBounds.lean: Lean proofs of lower bounds
`B ≤ C2 N` for the specific numbers needed to make AX-IC-0004 unconditional:
    N = 2(q-1) with q ∈ {3^8, 3^9, 5^5}, B = M(N) + 3,
plus whatever auxiliary bounds the proofs need (created recursively).

Each proof: take an optimal expression for N (decompose); in the sum case the smaller
summand y satisfies y*N <= 2^B (lemma sum_yN), and all such y are enumerated; in the
product case the smaller factor x <= sqrt N is enumerated.  Every resulting pair is
refuted with lower bounds from (F1), Zhang's Corollary 2 (proved), or a previously
generated lemma.  The generator is untrusted: Lean checks everything.

Usage: python scripts/gen_lean_specific_bounds.py > proofs/lean/AxiomIC/Two/SpecificBounds.lean
"""
import math
import sys

TARGETS = [2 * (3 ** 8 - 1), 2 * (3 ** 9 - 1), 2 * (5 ** 5 - 1)]
# --cor4: targets of the extension (r = 10..12 for 3, r = 6..7 for 5), level >= 4,
# with Zhang's Corollary 4 available as an explicit hypothesis `h4`.
TARGETS_COR4 = [2 * (3 ** r - 1) for r in (10, 11, 12)] + [2 * (5 ** r - 1) for r in (6, 7)]
# --t3: targets of the Thurber-conditional extension (r = 13, 14 for 3; r = 8 for 5), level >= 5,
# with Corollary 4 (proved: zhangCor4_holds) and (T3) as an explicit hypothesis `hT`.
TARGETS_T3 = [2 * (3 ** r - 1) for r in (13, 14)] + [2 * (5 ** 8 - 1)]
T3 = "--t3" in sys.argv
COR4 = "--cor4" in sys.argv or T3
PFX = "lbT_" if T3 else ("lb4_" if COR4 else "lb_")
LEVEL = 5 if T3 else (4 if COR4 else 3)
HYP = " (hT : ThurberT3)" if T3 else (" (h4 : ZhangCor4)" if COR4 else "")
H4 = "zhangCor4_holds" if T3 else "h4"

wt = lambda n: bin(n).count("1")  # noqa: E731
lemmas = {}   # N -> B (proved bound)
order = []
FUEL = 24


def M(n):
    return (n - 1).bit_length() - 1


def lb_f1(z):  # largest L with 2^(L-1) < z  ->  L <= C2 z
    return (z - 1).bit_length()


def lb_cor2(z):  # wt z >= 3: largest L with 2^(L-1) < 2z
    return (2 * z - 1).bit_length() if wt(z) >= 3 else 0


def lb_cor4(z):  # wt z >= 5 (only in --cor4 mode): largest L with 2^(L-1) < 4z
    return (4 * z - 1).bit_length() if (COR4 and wt(z) >= 5) else 0


def lb_t3(z):  # wt z >= 9 (only in --t3 mode): largest L with 2^(L-1) < 8z
    return (8 * z - 1).bit_length() if (T3 and wt(z) >= 9) else 0


def best(z):
    b = max(lb_f1(z), lb_cor2(z), lb_cor4(z), lb_t3(z), lemmas.get(z, 0))
    return b


def just(z, L):
    """Lean term proving `L ≤ C2 z`, using the cheapest sufficient source."""
    if lb_f1(z) >= L:
        return f"(le_trans (by norm_num) (C2_ge_of_lt (y := {z}) (k := {lb_f1(z) - 1}) (by norm_num) (by norm_num) (by norm_num)))"
    if lb_cor2(z) >= L:
        return (f"(le_trans (by norm_num) (C2_ge_cor2 (z := {z}) (k := {lb_cor2(z) - 1}) (by norm_num) (by norm_num) "
                f"(by rw [wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide) (by norm_num)))")
    if lb_cor4(z) >= L:
        return (f"(le_trans (by norm_num) (C2_ge_cor4 {H4} (z := {z}) (k := {lb_cor4(z) - 1}) (by norm_num) (by norm_num) "
                f"(by rw [wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide) (by norm_num)))")
    if lb_t3(z) >= L:
        return (f"(le_trans (by norm_num) (C2_ge_t3 hT (z := {z}) (k := {lb_t3(z) - 1}) (by norm_num) "
                f"(by rw [wt_eq_wtF (f := {FUEL}) (by norm_num)]; decide) (by norm_num)))")
    assert lemmas.get(z, 0) >= L
    ref = f"({PFX}{z} hT)" if T3 else (f"({PFX}{z} h4)" if COR4 else f"{PFX}{z}")
    return f"(le_trans (by norm_num) {ref})"


def need(z, L):
    """Ensure we can prove L ≤ C2 z; create a lemma if necessary.  Returns success."""
    if best(z) >= L:
        return True
    return make(z, L)


def make(N, B):
    """Create lemma lb_N : B ≤ C2 N, if provable by one level of case analysis."""
    if lemmas.get(N, 0) >= B:
        return True
    sum_cases, prod_cases = [], []
    Ymax = min(N // 2, 2 ** B // N)
    for y in range(2, Ymax + 1, 2):
        x = N - y
        # need Lx + Ly >= B with Ly = best(y)
        Ly = best(y)
        if not need(x, B - Ly):
            return False
        sum_cases.append((y, x, B - Ly, Ly))
    R = math.isqrt(N)
    for x in range(2, R + 1, 2):
        if N % x or (N // x) % 2:
            continue
        y = N // x
        Lx = best(x)
        if need(y, B - Lx):
            prod_cases.append((x, y, Lx, B - Lx))
            continue
        Ly = best(y)
        if need(x, B - Ly):
            prod_cases.append((x, y, B - Ly, Ly))
            continue
        return False
    lemmas[N] = B
    order.append((N, B, Ymax, sum_cases, R, prod_cases))
    return True


def emit(N, B, Ymax, sum_cases, R, prod_cases):
    L = []
    if R > 2500:  # large product-case enumeration: allow more elaboration time (weakens nothing)
        L.append("set_option maxHeartbeats 1000000 in")
    L.append(f"/-- `{B} ≤ ‖{N}‖₂` (M({N}) = {M(N)}). -/")
    L.append(f"theorem {PFX}{N}{HYP} : {B} ≤ C2 {N} := by")
    L.append("  by_contra hcon")
    L.append("  push Not at hcon")
    L.append(f"  obtain ⟨x, y, hxe, hye, hx2, hy2, hsplit, hc⟩ := decompose (n := {N}) (by norm_num) (by norm_num)")
    L.append("  rcases hsplit with hs | hm")
    # sum
    L.append("  · have key : ∀ x y : ℕ, 2 ∣ x → 2 ∣ y → 2 ≤ x → 2 ≤ y → y ≤ x → x + y = " + str(N) +
             " → C2 x + C2 y = C2 " + str(N) + " → False := by")
    L.append("      intro x y hxe hye hx2 hy2 hyx hs hc")
    L.append("      have hyN := sum_yN hxe hye hx2 hy2 hyx hs hc hcon")
    L.append(f"      rw [show (2:ℕ) ^ {B} = {2 ** B} by norm_num] at hyN")
    ys = [c[0] for c in sum_cases]
    if not ys:
        L.append("      omega")
    else:
        if len(ys) == 1:
            L.append(f"      obtain rfl : y = {ys[0]} := by omega")
        else:
            L.append(f"      rcases (show {' ∨ '.join(f'y = {y}' for y in ys)} by omega) with {' | '.join('rfl' for _ in ys)}")
        for (y, x, Lx, Ly) in sum_cases:
            ind = "      · " if len(ys) > 1 else "      "
            sub = "        " if len(ys) > 1 else "      "
            L.append(f"{ind}obtain rfl : x = {x} := by omega")
            L.append(f"{sub}have h1 : {Lx} ≤ C2 {x} := {just(x, Lx)}")
            L.append(f"{sub}have h2 : {Ly} ≤ C2 {y} := {just(y, Ly)}")
            L.append(f"{sub}omega")
    L.append("    rcases le_total y x with h | h")
    L.append("    · exact key x y hxe hye hx2 hy2 h hs hc")
    L.append("    · exact key y x hye hxe hy2 hx2 h (by omega) (by omega)")
    # product
    L.append("  · have key : ∀ x y : ℕ, 2 ∣ x → 2 ∣ y → 2 ≤ x → 2 ≤ y → x ≤ y → x * y = " + str(N) +
             " → C2 x + C2 y = C2 " + str(N) + " → False := by")
    L.append("      intro x y hxe hye hx2 hy2 hxy hm hc")
    L.append(f"      have hxR : x ≤ {R} := by nlinarith")
    xs = [c[0] for c in prod_cases]
    if not xs:
        L.append("      interval_cases x <;> omega")
    else:
        L.append(f"      rcases (show {' ∨ '.join(f'x = {x}' for x in xs)} by interval_cases x <;> omega) with "
                 f"{' | '.join('rfl' for _ in xs)}")
        for (x, y, Lx, Ly) in prod_cases:
            ind = "      · " if len(xs) > 1 else "      "
            sub = "        " if len(xs) > 1 else "      "
            L.append(f"{ind}obtain rfl : y = {y} := by omega")
            L.append(f"{sub}have h1 : {Lx} ≤ C2 {x} := {just(x, Lx)}")
            L.append(f"{sub}have h2 : {Ly} ≤ C2 {y} := {just(y, Ly)}")
            L.append(f"{sub}omega")
    L.append("    rcases le_total x y with h | h")
    L.append("    · exact key x y hxe hye hx2 hy2 h hm hc")
    L.append("    · exact key y x hye hxe hy2 hx2 h (by rw [mul_comm]; exact hm) (by omega)")
    return "\n".join(L)


def main():
    for N in (TARGETS_T3 if T3 else (TARGETS_COR4 if COR4 else TARGETS)):
        ok = make(N, M(N) + LEVEL)
        if not ok:
            print(f"-- FAILED to generate a proof for {N}", file=sys.stderr)
            sys.exit(1)
    out = ["/-",
           "Axiom Research — specific lower bounds for 2-complexity (GENERATED by",
           "scripts/gen_lean_specific_bounds.py; do not edit).  Lean checks every case.",
           "-/",
           ("import AxiomIC.Two.ThurberTools" if T3 else ("import AxiomIC.Two.ExtTools" if COR4 else "import AxiomIC.Two.LowerBoundTools")),
           "",
           "namespace AxiomIC.Two",
           ""]
    for item in order:
        out.append(emit(*item))
        out.append("")
    out.append("end AxiomIC.Two")
    print("\n".join(out))
    print("-- lemmas: " + ", ".join(f"{N}:{B}" for N, B, *_ in order), file=sys.stderr)


if __name__ == "__main__":
    main()
