/-
Axiom Research — faithfulness of the formal definitions to Zhang (INTEGERS 24 (2024) A109).

1. `C2` (defined as a minimum over expression trees, "the minimal number of 2's needed to
   express n using only addition and multiplication (and parentheses)") also satisfies
   Zhang's recursive definition: ‖2‖₂ = 1 and, for other n ∈ 2ℤ⁺,
   ‖n‖₂ = min_{a,b ∈ 2ℤ⁺, a+b=n or ab=n} (‖a‖₂ + ‖b‖₂).
2. Zhang's Corollary 2, stated literally (real logarithm; "not expressible as a sum of
   (one or) two powers of 2"), follows from the weight form `zhangCor2_holds`.
-/
import AxiomIC.Two.ZhangCor2
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AxiomIC.Two

open AxiomIC

theorem C2_two_eq : C2 2 = 1 := by
  apply le_antisymm C2_two_le
  have := C2_ge_of_lt (y := 2) (k := 0) (by norm_num) le_rfl (by norm_num)
  omega

/-- Zhang's recursive definition holds for `C2`: for even `n ≥ 4`, `C2 n` is the least value
of `C2 a + C2 b` over even `a, b ≥ 2` with `a + b = n` or `a * b = n`. -/
theorem C2_isLeast_split {n : ℕ} (hn : 2 ∣ n) (h4 : 4 ≤ n) :
    IsLeast {k | ∃ a b, 2 ∣ a ∧ 2 ∣ b ∧ 2 ≤ a ∧ 2 ≤ b ∧ (a + b = n ∨ a * b = n) ∧
      k = C2 a + C2 b} (C2 n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hx, hy, hx2, hy2, hs, hc⟩ := decompose hn h4
    exact ⟨x, y, hx, hy, hx2, hy2, hs, hc.symm⟩
  · rintro k ⟨a, b, ha, hb, ha2, hb2, hs, rfl⟩
    rcases hs with rfl | rfl
    · exact C2_add_le ha ha2 hb hb2
    · exact C2_mul_le ha ha2 hb hb2

theorem wt_eq_zero_imp : ∀ n, wt n = 0 → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [wt_double] at h
      have := ih k (by omega) h
      omega
  · rw [wt_double_add_one] at h
    omega

theorem wt_le_one_imp : ∀ n, 0 < n → wt n ≤ 1 → ∃ a, n = 2 ^ a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [wt_double] at h
    obtain ⟨a, rfl⟩ := ih k (by omega) (by omega) h
    exact ⟨a + 1, by ring⟩
  · rw [wt_double_add_one] at h
    have := wt_eq_zero_imp k (by omega)
    subst this
    exact ⟨0, rfl⟩

theorem wt_le_two_imp : ∀ n, 0 < n → wt n ≤ 2 →
    (∃ a, n = 2 ^ a) ∨ ∃ a b, n = 2 ^ a + 2 ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [wt_double] at h
    rcases ih k (by omega) (by omega) h with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact Or.inl ⟨a + 1, by ring⟩
    · exact Or.inr ⟨a + 1, b + 1, by ring⟩
  · rw [wt_double_add_one] at h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl ⟨0, rfl⟩
    · obtain ⟨a, rfl⟩ := wt_le_one_imp k hk (by omega)
      exact Or.inr ⟨a + 1, 0, by ring⟩

/-- **Zhang's Corollary 2, literal statement.** Let `n ∈ 2ℤ⁺`. If `n` is not expressible as a
sum of (one or) two powers of 2, then `log₂ n + 1 ≤ ‖n‖₂`. -/
theorem zhang_cor2_literal (n : ℕ) (hn : 2 ∣ n) (hpos : 0 < n)
    (hone : ¬ ∃ a, n = 2 ^ a) (htwo : ¬ ∃ a b, n = 2 ^ a + 2 ^ b) :
    Real.logb 2 n + 1 ≤ (C2 n : ℝ) := by
  have hw : 3 ≤ wt n := by
    by_contra h
    rcases wt_le_two_imp n hpos (by omega) with h1 | h2
    · exact hone h1
    · exact htwo h2
  have h := zhangCor2_holds n hn hpos hw
  have hR : (2 : ℝ) * n ≤ (2 : ℝ) ^ C2 n := by exact_mod_cast h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hpos
  have h1 : Real.logb 2 ((2 : ℝ) * n) ≤ Real.logb 2 ((2 : ℝ) ^ C2 n) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hR
  rw [Real.logb_mul (by norm_num) hnR.ne', Real.logb_self_eq_one (by norm_num),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  linarith

end AxiomIC.Two
