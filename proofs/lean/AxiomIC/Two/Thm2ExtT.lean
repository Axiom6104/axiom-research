/-
Axiom Research — AX-IC-0006 extended one more step, CONDITIONAL on Thurber's theorem
(Pacific J. Math. 49 (1973) 229–242), taken as the explicit hypothesis `ThurberThm`
(ν(n) ≥ 9 ⇒ ℓ(n) ≥ λ(n) + 4; see ThurberTools.lean):
  ‖2^m·6^r‖₂ = m + 3r for 1 ≤ r ≤ 14,   ‖2^m·10^r‖₂ = m + 4r for 1 ≤ r ≤ 8.
Hence, under that hypothesis, the least r at which Zhang's Conjecture 2 fails lies in
[15, 16] for 6^r and in [9, 10] for 10^r.
-/
import AxiomIC.Two.SumCasesT
import AxiomIC.Two.Thm2ExtFull

namespace AxiomIC.Two

theorem sum3T (hT : ThurberT3) : ∀ r, 1 ≤ r → r ≤ 14 → SumOK (3 ^ r) (2 * r) := by
  intro r h1 h14
  rcases Nat.lt_or_ge r 13 with hr | hr
  · exact sum3X zhangCor4_holds r h1 (by omega)
  · rcases (show r = 13 ∨ r = 14 by omega) with rfl | rfl
    · exact sumT_3_13 hT
    · exact sumT_3_14 hT

theorem sum5T (hT : ThurberT3) : ∀ r, 1 ≤ r → r ≤ 8 → SumOK (5 ^ r) (3 * r) := by
  intro r h1 h8
  rcases Nat.lt_or_ge r 8 with hr | hr
  · exact sum5X zhangCor4_holds r h1 (by omega)
  · obtain rfl : r = 8 := by omega
    exact sumT_5_8 hT

theorem L3T (hT : ThurberT3) : ∀ r, 1 ≤ r → r ≤ 14 → ∀ s, 1 ≤ s → s + 2 * r ≤ C2 (2 ^ s * 3 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr14
  exact step 3 2 r Nat.prime_three (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum3T hT r hr1 hr14)

theorem L5T (hT : ThurberT3) : ∀ r, 1 ≤ r → r ≤ 8 → ∀ s, 1 ≤ s → s + 3 * r ≤ C2 (2 ^ s * 5 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr8
  exact step 5 3 r (by norm_num) (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum5T hT r hr1 hr8)

/-- **Conditional on Thurber (1973):** `‖2^m 6^r‖₂ = m + 3r` for `1 ≤ r ≤ 14`. -/
theorem C2_two_pow_mul_six_pow_eq_r14 (hT : ThurberThm) (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 14) :
    C2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 6 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_six_pow_le r hr1
    omega
  · have h := L3T (thurberT3_of_thm hT) r hr1 hr (m + r) (by omega)
    have e : 2 ^ (m + r) * 3 ^ r = 2 ^ m * 6 ^ r := by
      rw [pow_add, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

/-- **Conditional on Thurber (1973):** `‖2^m 10^r‖₂ = m + 4r` for `1 ≤ r ≤ 8`. -/
theorem C2_two_pow_mul_ten_pow_eq_r8 (hT : ThurberThm) (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 8) :
    C2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 10 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_ten_pow_le r hr1
    omega
  · have h := L5T (thurberT3_of_thm hT) r hr1 hr (m + r) (by omega)
    have e : 2 ^ (m + r) * 5 ^ r = 2 ^ m * 10 ^ r := by
      rw [pow_add, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

end AxiomIC.Two
