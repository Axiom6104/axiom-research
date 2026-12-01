/-
Axiom Research — immediate consequences for Zhang's Questions 2(2) and 4
(INTEGERS 24 (2024) A109, Section 4, read from the published PDF, p. 10):
* Q2(2): "For l not divisible by 3, ‖(3l)^r‖_l = 3r for all r ≥ 1, and if l > 1, then
  ‖l^m·(3l)^r‖_l = m + 3r for all m ≥ 0 and r ≥ 1."  Zhang notes that l = 2 is a case of
  Conjecture 2; the answer for l = 2 is negative.
* Q4: "For l = 2, should one expect Conjecture 2 to hold in a more general form, i.e.,
  ‖2^m·(2^u + 2)^r‖₂ = m + (u+1)r for all m ≥ 0, u ≥ 2, and r ≥ 1?"  Negative (u = 2, 3, 4).
-/
import AxiomIC.Two.Conj2Disproof

namespace AxiomIC.Two

/-- Q2(2), l = 2, first clause: `‖6^r‖₂ = 3r` fails (r = 16). -/
theorem zhang_q2_2_l2_false : ¬ ∀ r : ℕ, 1 ≤ r → C2 (6 ^ r) = 3 * r := by
  intro h
  have h1 := h 16 (by norm_num)
  have h2 := C2_six_pow_16
  omega

/-- `‖18^8‖₂ ≤ 39` (18 = 2^4 + 2). -/
theorem C2_eighteen_pow_8 : C2 (18 ^ 8) ≤ 39 := by
  have h := C2_two_pow_mul_le 7 (z := 2 * 3 ^ 16) (by norm_num) (by norm_num)
  have e : 2 ^ 7 * (2 * 3 ^ 16) = 18 ^ 8 := by norm_num
  rw [e] at h
  have := C2_two_mul_three_pow_16
  omega

/-- Q4 has a negative answer: the formula fails for u = 2 (r = 16), u = 3 (r = 10) and
u = 4 (r = 8), with m = 0. -/
theorem zhang_q4_false :
    ¬ ∀ m u r : ℕ, 2 ≤ u → 1 ≤ r → C2 (2 ^ m * (2 ^ u + 2) ^ r) = m + (u + 1) * r := by
  intro h
  have h1 := h 0 4 8 (by norm_num) (by norm_num)
  have h2 := C2_eighteen_pow_8
  rw [show 2 ^ 0 * (2 ^ 4 + 2) ^ 8 = 18 ^ 8 by norm_num] at h1
  omega

theorem zhang_q4_false_u2 :
    ¬ ∀ m r : ℕ, 1 ≤ r → C2 (2 ^ m * (2 ^ 2 + 2) ^ r) = m + 3 * r := by
  intro h
  have h1 := h 0 16 (by norm_num)
  have h2 := C2_six_pow_16
  rw [show 2 ^ 0 * (2 ^ 2 + 2) ^ 16 = 6 ^ 16 by norm_num] at h1
  omega

theorem zhang_q4_false_u3 :
    ¬ ∀ m r : ℕ, 1 ≤ r → C2 (2 ^ m * (2 ^ 3 + 2) ^ r) = m + 4 * r := by
  intro h
  have h1 := h 0 10 (by norm_num)
  have h2 := C2_ten_pow_10
  rw [show 2 ^ 0 * (2 ^ 3 + 2) ^ 10 = 10 ^ 10 by norm_num] at h1
  omega

end AxiomIC.Two
