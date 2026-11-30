/-
Axiom Research — AX-IC-0004 (conditional on Zhang's Corollaries 2 and 4, stated as
hypotheses `ZhangCor2`, `ZhangCor4`; see `AxiomIC/Two/Induction.lean`).

  L₃(r): ∀ s ≥ 1, s + 2r ≤ ‖2^s 3^r‖₂     for 1 ≤ r ≤ 9
  L₅(r): ∀ s ≥ 1, s + 3r ≤ ‖2^s 5^r‖₂     for 1 ≤ r ≤ 5
Hence ‖2^m 6^r‖₂ = m + 3r (r ≤ 9) and ‖2^m 10^r‖₂ = m + 4r (r ≤ 5) for all m ≥ 0.
-/
import AxiomIC.Two.SumCases
import AxiomIC.Two.Conj2Disproof

namespace AxiomIC.Two

theorem sum3 (h2 : ZhangCor2) (h4 : ZhangCor4) :
    ∀ r, 1 ≤ r → r ≤ 9 → SumOK (3 ^ r) (2 * r) := by
  intro r h1 h9
  interval_cases r
  · exact sum_3_1 h2 h4
  · exact sum_3_2 h2 h4
  · exact sum_3_3 h2 h4
  · exact sum_3_4 h2 h4
  · exact sum_3_5 h2 h4
  · exact sum_3_6 h2 h4
  · exact sum_3_7 h2 h4
  · exact sum_3_8 h2 h4
  · exact sum_3_9 h2 h4

theorem sum5 (h2 : ZhangCor2) (h4 : ZhangCor4) :
    ∀ r, 1 ≤ r → r ≤ 5 → SumOK (5 ^ r) (3 * r) := by
  intro r h1 h5
  interval_cases r
  · exact sum_5_1 h2 h4
  · exact sum_5_2 h2 h4
  · exact sum_5_3 h2 h4
  · exact sum_5_4 h2 h4
  · exact sum_5_5 h2 h4

theorem L3 (h2 : ZhangCor2) (h4 : ZhangCor4) :
    ∀ r, 1 ≤ r → r ≤ 9 → ∀ s, 1 ≤ s → s + 2 * r ≤ C2 (2 ^ s * 3 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr9
  exact step 3 2 r Nat.prime_three (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum3 h2 h4 r hr1 hr9)

theorem L5 (h2 : ZhangCor2) (h4 : ZhangCor4) :
    ∀ r, 1 ≤ r → r ≤ 5 → ∀ s, 1 ≤ s → s + 3 * r ≤ C2 (2 ^ s * 5 ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr1 hr5
  exact step 5 3 r (by norm_num) (by norm_num) hr1
    (fun i hi1 hir => ih i hir hi1 (by omega)) (sum5 h2 h4 r hr1 hr5)

theorem C2_six_pow_le (r : ℕ) (hr : 1 ≤ r) : C2 (6 ^ r) ≤ 3 * r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h := C2_mul_pow_le (z := 6) (w := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k
  rw [← pow_succ'] at h
  have := C2_six_le
  have h5 : k * C2 6 ≤ k * 3 := Nat.mul_le_mul_left k this
  omega

theorem C2_ten_pow_le (r : ℕ) (hr : 1 ≤ r) : C2 (10 ^ r) ≤ 4 * r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h := C2_mul_pow_le (z := 10) (w := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k
  rw [← pow_succ'] at h
  have := C2_ten_le
  have h5 : k * C2 10 ≤ k * 4 := Nat.mul_le_mul_left k this
  omega

/-- **AX-IC-0004 (6).** Assuming Zhang's Corollaries 2 and 4:
`‖2^m 6^r‖₂ = m + 3r` for all `m ≥ 0` and `1 ≤ r ≤ 9`. -/
theorem C2_two_pow_mul_six_pow (h2 : ZhangCor2) (h4 : ZhangCor4) (m r : ℕ)
    (hr1 : 1 ≤ r) (hr9 : r ≤ 9) : C2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 6 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_six_pow_le r hr1
    omega
  · have h := L3 h2 h4 r hr1 hr9 (m + r) (by omega)
    have e : 2 ^ (m + r) * 3 ^ r = 2 ^ m * 6 ^ r := by
      rw [pow_add, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

/-- **AX-IC-0004 (10).** Assuming Zhang's Corollaries 2 and 4:
`‖2^m 10^r‖₂ = m + 4r` for all `m ≥ 0` and `1 ≤ r ≤ 5`. -/
theorem C2_two_pow_mul_ten_pow (h2 : ZhangCor2) (h4 : ZhangCor4) (m r : ℕ)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5) : C2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  apply le_antisymm
  · have h := C2_two_pow_mul_le m (z := 10 ^ r) (dvd_pow (by norm_num) (by omega))
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1))
    have := C2_ten_pow_le r hr1
    omega
  · have h := L5 h2 h4 r hr1 hr5 (m + r) (by omega)
    have e : 2 ^ (m + r) * 5 ^ r = 2 ^ m * 10 ^ r := by
      rw [pow_add, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]; ring
    rw [e] at h
    omega

end AxiomIC.Two
