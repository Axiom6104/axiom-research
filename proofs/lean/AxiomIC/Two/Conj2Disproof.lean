/-
Axiom Research — AX-IC-0005: Zhang's Conjecture 2 is false (unconditional).

Zhang (INTEGERS 24 (2024) A109, Conjecture 2): for all m ≥ 0, r ≥ 1,
  ‖2^m 6^r‖₂ = m + 3r   and   ‖2^m 10^r‖₂ = m + 4r.
We exhibit explicit expressions (kernel-checked) and use submultiplicativity.
The expression terms are transcribed mechanically from results/AX-IC-0005-certificates.json.
No hypotheses from Zhang's paper are used in this file.
-/
import AxiomIC.Two.Basic

namespace AxiomIC.Two

open AxiomIC

/-- An expression for `2 * 3^16` with 32 twos. -/
def cert3 : Expr := (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one .one))))))) (.add .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one))))))))))))))))))))))))

/-- An expression for `2^4 * 5^10` with 33 twos. -/
def cert5 : Expr := (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul (.add .one (.mul .one .one)) (.mul (.add .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one))))))))))) (.add .one (.mul .one (.mul (.add .one (.mul .one .one)) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one)))))))))))))))))

theorem cert3_spec : val2 cert3 = 2 * 3 ^ 16 ∧ cert3.ones = 32 := by decide

theorem cert5_spec : val2 cert5 = 2 ^ 4 * 5 ^ 10 ∧ cert5.ones = 33 := by decide

theorem C2_two_mul_three_pow_16 : C2 (2 * 3 ^ 16) ≤ 32 := by
  have := C2_le_ones cert3; rwa [cert3_spec.1, cert3_spec.2] at this

theorem C2_cert5 : C2 (2 ^ 4 * 5 ^ 10) ≤ 33 := by
  have := C2_le_ones cert5; rwa [cert5_spec.1, cert5_spec.2] at this

theorem C2_six_le : C2 6 ≤ 3 := by
  simpa [val2, Expr.ones] using C2_le_ones (Expr.add .one (.mul .one .one))

theorem C2_ten_le : C2 10 ≤ 4 := by
  simpa [val2, Expr.ones] using C2_le_ones (Expr.add .one (.mul .one (.add .one .one)))

/-- `‖6^16‖₂ ≤ 47` (Conjecture 2 predicts 48). -/
theorem C2_six_pow_16 : C2 (6 ^ 16) ≤ 47 := by
  have h := C2_two_pow_mul_le 15 (z := 2 * 3 ^ 16) (by norm_num) (by norm_num)
  have e : 2 ^ 15 * (2 * 3 ^ 16) = 6 ^ 16 := by norm_num
  rw [e] at h
  have := C2_two_mul_three_pow_16
  omega

/-- `‖10^10‖₂ ≤ 39` (Conjecture 2 predicts 40). -/
theorem C2_ten_pow_10 : C2 (10 ^ 10) ≤ 39 := by
  have h := C2_two_pow_mul_le 6 (z := 2 ^ 4 * 5 ^ 10) (by norm_num) (by norm_num)
  have e : 2 ^ 6 * (2 ^ 4 * 5 ^ 10) = 10 ^ 10 := by norm_num
  rw [e] at h
  have := C2_cert5
  omega

/-- **Theorem B (6).** For all `m ≥ 0` and `r ≥ 16`: `‖2^m 6^r‖₂ ≤ m + 3r - 1`. -/
theorem C2_two_pow_mul_six_pow_le (m r : ℕ) (hr : 16 ≤ r) :
    C2 (2 ^ m * 6 ^ r) ≤ m + 3 * r - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 16 + k := ⟨r - 16, by omega⟩
  have h1 := C2_mul_pow_le (z := 6 ^ 16) (w := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k
  rw [← pow_add] at h1
  have h2 := C2_two_pow_mul_le m (z := 6 ^ (16 + k)) (dvd_pow (by norm_num) (by omega))
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 16 + k)))
  have h3 := C2_six_pow_16
  have h4 := C2_six_le
  have h5 : k * C2 6 ≤ k * 3 := Nat.mul_le_mul_left k h4
  omega

/-- **Theorem B (10).** For all `m ≥ 0` and `r ≥ 10`: `‖2^m 10^r‖₂ ≤ m + 4r - 1`. -/
theorem C2_two_pow_mul_ten_pow_le (m r : ℕ) (hr : 10 ≤ r) :
    C2 (2 ^ m * 10 ^ r) ≤ m + 4 * r - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 10 + k := ⟨r - 10, by omega⟩
  have h1 := C2_mul_pow_le (z := 10 ^ 10) (w := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) k
  rw [← pow_add] at h1
  have h2 := C2_two_pow_mul_le m (z := 10 ^ (10 + k)) (dvd_pow (by norm_num) (by omega))
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 10 + k)))
  have h3 := C2_ten_pow_10
  have h4 := C2_ten_le
  have h5 : k * C2 10 ≤ k * 4 := Nat.mul_le_mul_left k h4
  omega

/-- **Zhang's Conjecture 2 (first part) is false.** -/
theorem zhang_conj2_six_false :
    ¬ ∀ m r : ℕ, 1 ≤ r → C2 (2 ^ m * 6 ^ r) = m + 3 * r := by
  intro h
  have h1 := h 0 16 (by norm_num)
  have h2 := C2_two_pow_mul_six_pow_le 0 16 le_rfl
  omega

/-- **Zhang's Conjecture 2 (second part) is false.** -/
theorem zhang_conj2_ten_false :
    ¬ ∀ m r : ℕ, 1 ≤ r → C2 (2 ^ m * 10 ^ r) = m + 4 * r := by
  intro h
  have h1 := h 0 10 (by norm_num)
  have h2 := C2_two_pow_mul_ten_pow_le 0 10 le_rfl
  omega

/-- Asymptotic consequence: `‖6^(16k)‖₂ ≤ 47k` and `‖10^(10k)‖₂ ≤ 39k` for `k ≥ 1`. -/
theorem C2_six_pow_16k (k : ℕ) (hk : 1 ≤ k) : C2 (6 ^ (16 * k)) ≤ 47 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := C2_mul_pow_le (z := 6 ^ 16) (w := 6 ^ 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) j
  rw [← pow_mul, ← pow_add] at h
  have e : 16 + 16 * j = 16 * (j + 1) := by ring
  rw [e] at h
  have := C2_six_pow_16
  have h5 : j * C2 (6 ^ 16) ≤ j * 47 := Nat.mul_le_mul_left j this
  nlinarith

theorem C2_ten_pow_10k (k : ℕ) (hk : 1 ≤ k) : C2 (10 ^ (10 * k)) ≤ 39 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := C2_mul_pow_le (z := 10 ^ 10) (w := 10 ^ 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) j
  rw [← pow_mul, ← pow_add] at h
  have e : 10 + 10 * j = 10 * (j + 1) := by ring
  rw [e] at h
  have := C2_ten_pow_10
  have h5 : j * C2 (10 ^ 10) ≤ j * 39 := Nat.mul_le_mul_left j this
  nlinarith

end AxiomIC.Two
