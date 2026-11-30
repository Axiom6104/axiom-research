/-
Axiom Research — AX-IC-0004, UNCONDITIONAL.

The only results of Zhang's paper used are re-proved here: Corollary 2 (`zhangCor2_holds`).
Zhang's Corollary 4 is NOT used: its single use in the conditional proof (the case
`Lb = 2`, `y = 2`) is replaced by `close2_s2` (s ≥ 2, via a mod-4 argument and
Corollary 2) and by the generated lemmas `lb_13120`, `lb_39364`, `lb_6248` (s = 1).
-/
import AxiomIC.Two.SumCasesU

namespace AxiomIC.Two

theorem sum3U : ∀ r, 1 ≤ r → r ≤ 9 → SumOK (3 ^ r) (2 * r) := by
  intro r h1 h9
  interval_cases r
  · exact sumU_3_1
  · exact sumU_3_2
  · exact sumU_3_3
  · exact sumU_3_4
  · exact sumU_3_5
  · exact sumU_3_6
  · exact sumU_3_7
  · exact sumU_3_8
  · exact sumU_3_9

theorem sum5U : ∀ r, 1 ≤ r → r ≤ 5 → SumOK (5 ^ r) (3 * r) := by
  intro r h1 h5
  interval_cases r
  · exact sumU_5_1
  · exact sumU_5_2
  · exact sumU_5_3
  · exact sumU_5_4
  · exact sumU_5_5

theorem L3U : ∀ r, 1 ≤ r → r ≤ 9 → ∀ s, 1 ≤ s → s + 2 * r ≤ C2 (2 ^ s * 3 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr9
  exact step 3 2 r Nat.prime_three (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum3U r hr1 hr9)

theorem L5U : ∀ r, 1 ≤ r → r ≤ 5 → ∀ s, 1 ≤ s → s + 3 * r ≤ C2 (2 ^ s * 5 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr5
  exact step 5 3 r (by norm_num) (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum5U r hr1 hr5)

/-- **AX-IC-0004 (6), unconditional.** `‖2^m 6^r‖₂ = m + 3r` for all `m ≥ 0`, `1 ≤ r ≤ 9`. -/
theorem C2_two_pow_mul_six_pow_eq (m r : ℕ) (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    C2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 6 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_six_pow_le r hr1
    omega
  · have h := L3U r hr1 hr9 (m + r) (by omega)
    have e : 2 ^ (m + r) * 3 ^ r = 2 ^ m * 6 ^ r := by
      rw [pow_add, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

/-- **AX-IC-0004 (10), unconditional.** `‖2^m 10^r‖₂ = m + 4r` for all `m ≥ 0`, `1 ≤ r ≤ 5`. -/
theorem C2_two_pow_mul_ten_pow_eq (m r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    C2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 10 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_ten_pow_le r hr1
    omega
  · have h := L5U r hr1 hr5 (m + r) (by omega)
    have e : 2 ^ (m + r) * 5 ^ r = 2 ^ m * 10 ^ r := by
      rw [pow_add, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

end AxiomIC.Two
