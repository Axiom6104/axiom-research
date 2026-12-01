/-
Axiom Research — EXTENSION of AX-IC-0004 (narrows AX-IC-0006), CONDITIONAL on Zhang's
Corollary 4 (`ZhangCor4`, an explicit hypothesis; INTEGERS 24 (2024) A109, Cor. 4):
  ‖2^m·6^r‖₂ = m + 3r for 1 ≤ r ≤ 12,   ‖2^m·10^r‖₂ = m + 4r for 1 ≤ r ≤ 7.
Consequently the least r at which Zhang's Conjecture 2 fails is in [13, 16] for 6^r and
in [8, 10] for 10^r (the upper ends by `C2_two_pow_mul_six_pow_le` / `…ten…`).
-/
import AxiomIC.Two.SumCasesX
import AxiomIC.Two.Thm2ExtU

namespace AxiomIC.Two

theorem sum3X (h4 : ZhangCor4) : ∀ r, 1 ≤ r → r ≤ 12 → SumOK (3 ^ r) (2 * r) := by
  intro r h1 h12
  rcases Nat.lt_or_ge r 10 with hr | hr
  · exact sum3U r h1 (by omega)
  · interval_cases r
    · exact sumX_3_10 h4
    · exact sumX_3_11 h4
    · exact sumX_3_12 h4

theorem sum5X (h4 : ZhangCor4) : ∀ r, 1 ≤ r → r ≤ 7 → SumOK (5 ^ r) (3 * r) := by
  intro r h1 h7
  rcases Nat.lt_or_ge r 6 with hr | hr
  · exact sum5U r h1 (by omega)
  · interval_cases r
    · exact sumX_5_6 h4
    · exact sumX_5_7 h4

theorem L3X (h4 : ZhangCor4) : ∀ r, 1 ≤ r → r ≤ 12 → ∀ s, 1 ≤ s → s + 2 * r ≤ C2 (2 ^ s * 3 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr12
  exact step 3 2 r Nat.prime_three (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum3X h4 r hr1 hr12)

theorem L5X (h4 : ZhangCor4) : ∀ r, 1 ≤ r → r ≤ 7 → ∀ s, 1 ≤ s → s + 3 * r ≤ C2 (2 ^ s * 5 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr7
  exact step 5 3 r (by norm_num) (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum5X h4 r hr1 hr7)

/-- **Extension (6).** Assuming Zhang's Corollary 4: `‖2^m 6^r‖₂ = m + 3r` for `r ≤ 12`. -/
theorem C2_two_pow_mul_six_pow_eq_ext (h4 : ZhangCor4) (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 12) :
    C2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 6 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_six_pow_le r hr1
    omega
  · have h := L3X h4 r hr1 hr (m + r) (by omega)
    have e : 2 ^ (m + r) * 3 ^ r = 2 ^ m * 6 ^ r := by
      rw [pow_add, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

/-- **Extension (10).** Assuming Zhang's Corollary 4: `‖2^m 10^r‖₂ = m + 4r` for `r ≤ 7`. -/
theorem C2_two_pow_mul_ten_pow_eq_ext (h4 : ZhangCor4) (m r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) :
    C2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 10 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_ten_pow_le r hr1
    omega
  · have h := L5X h4 r hr1 hr (m + r) (by omega)
    have e : 2 ^ (m + r) * 5 ^ r = 2 ^ m * 10 ^ r := by
      rw [pow_add, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

end AxiomIC.Two
