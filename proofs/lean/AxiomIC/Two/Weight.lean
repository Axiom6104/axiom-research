/-
Axiom Research — binary weight (number of 1-bits), with a kernel-computable form.
-/
import AxiomIC.Two.Basic

namespace AxiomIC.Two

/-- Binary weight with explicit fuel (structural recursion, so `decide` can evaluate it). -/
def wtF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 2 + wtF f (n / 2)

theorem wtF_zero_right : ∀ f, wtF f 0 = 0
  | 0 => rfl
  | f + 1 => by simp [wtF, wtF_zero_right f]

theorem lt_two_pow_self' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem wtF_stable : ∀ f g n, n < 2 ^ f → f ≤ g → wtF g n = wtF f n
  | 0, g, n, h, _ => by
    have : n = 0 := by simpa using h
    subst this; rw [wtF_zero_right, wtF_zero_right]
  | f + 1, 0, _, _, hfg => absurd hfg (by omega)
  | f + 1, g + 1, n, h, hfg => by
    simp only [wtF]
    rw [wtF_stable f g (n / 2) (by rw [pow_succ] at h; omega) (by omega)]

/-- Binary weight: the number of 1-bits of `n`. -/
def wt (n : ℕ) : ℕ := wtF n n

theorem wt_eq_wtF {n f : ℕ} (h : n < 2 ^ f) : wt n = wtF f n := by
  unfold wt
  rcases le_total f n with hfn | hnf
  · exact wtF_stable f n n h hfn
  · exact (wtF_stable n f n (lt_two_pow_self' n) hnf).symm

theorem wt_zero : wt 0 = 0 := rfl

theorem wt_double (n : ℕ) : wt (2 * n) = wt n := by
  rw [wt_eq_wtF (f := n + 1) (by rw [pow_succ]; have := lt_two_pow_self' n; omega),
    wt_eq_wtF (lt_two_pow_self' n)]
  simp only [wtF]
  rw [show 2 * n / 2 = n by omega, Nat.mul_mod_right, zero_add]

theorem wt_double_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  rw [wt_eq_wtF (f := n + 1) (by rw [pow_succ]; have := lt_two_pow_self' n; omega),
    wt_eq_wtF (lt_two_pow_self' n)]
  simp only [wtF]
  rw [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]
  ring

theorem wt_pow_mul (j n : ℕ) : wt (2 ^ j * n) = wt n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_comm (2 ^ j) 2, mul_assoc, wt_double, ih]

/-- Concatenation of bit strings: if `B < 2^t` then `wt (2^t * A + B) = wt A + wt B`. -/
theorem wt_shift_add : ∀ t A B, B < 2 ^ t → wt (2 ^ t * A + B) = wt A + wt B
  | 0, A, B, h => by
    have : B = 0 := by simpa using h
    subst this; simp [wt_zero]
  | t + 1, A, B, h => by
    rcases Nat.even_or_odd' B with ⟨B', rfl | rfl⟩
    · have hB' : B' < 2 ^ t := by rw [pow_succ] at h; omega
      rw [show 2 ^ (t + 1) * A + 2 * B' = 2 * (2 ^ t * A + B') by ring, wt_double, wt_double,
        wt_shift_add t A B' hB']
    · have hB' : B' < 2 ^ t := by rw [pow_succ] at h; omega
      rw [show 2 ^ (t + 1) * A + (2 * B' + 1) = 2 * (2 ^ t * A + B') + 1 by ring,
        wt_double_add_one, wt_double_add_one, wt_shift_add t A B' hB']
      ring

/-- If `x + 2^j = 2^s q` with `j ≤ s` and `q ≥ 1`, then `wt x ≥ wt (q - 1)`.
(Indeed `x = 2^j (2^(s-j) (q-1) + (2^(s-j) - 1))` and the two parts occupy disjoint bits.) -/
theorem wt_lower {q j s x : ℕ} (hq : 1 ≤ q) (hjs : j ≤ s) (hx : x + 2 ^ j = 2 ^ s * q) :
    wt (q - 1) ≤ wt x := by
  obtain ⟨t, rfl⟩ : ∃ t, s = j + t := ⟨s - j, by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A, q = A + 1 := ⟨q - 1, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ t = B + 1 := ⟨2 ^ t - 1, by have : 0 < 2 ^ t := (by positivity); omega⟩
  have hxe : x = 2 ^ j * (2 ^ t * A + B) := by
    apply Nat.add_right_cancel (m := 2 ^ j)
    rw [hx, pow_add, hB]; ring
  rw [hxe, wt_pow_mul, wt_shift_add t A B (by omega)]
  simp

end AxiomIC.Two
