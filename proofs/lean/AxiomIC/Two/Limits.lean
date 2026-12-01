/-
Axiom Research — the limit statements of Theorem B, formally:
  lim_{r→∞} ‖6^r‖₂ / r  exists and lies in [log₂ 6, 139/48],
  lim_{r→∞} ‖10^r‖₂ / r exists and lies in [log₂ 10, 19/5].
Existence is Fekete's lemma (Mathlib's `Subadditive.tendsto_lim`).
-/
import AxiomIC.Two.Asymptotic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AxiomIC.Two

open AxiomIC Filter Topology

theorem C2_one : C2 1 = 0 := by
  have : {k | ∃ e : Expr, val2 e = 1 ∧ e.ones = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro e he
    have := two_le_val2 e
    omega
  unfold C2
  rw [this, Nat.sInf_empty]

/-- `r ↦ ‖b^r‖₂` is subadditive for even `b ≥ 2` (with the junk value `‖1‖₂ = 0` at r = 0). -/
theorem subadditive_C2_pow {b : ℕ} (hb : 2 ∣ b) (hb2 : 2 ≤ b) :
    Subadditive (fun r : ℕ => (C2 (b ^ r) : ℝ)) := by
  intro m n
  simp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [C2_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [C2_one]
  have h := C2_mul_le (x := b ^ m) (y := b ^ n) (dvd_pow hb (by omega))
    (le_trans hb2 (Nat.le_self_pow (by omega) b)) (dvd_pow hb (by omega))
    (le_trans hb2 (Nat.le_self_pow (by omega) b))
  rw [← pow_add] at h
  exact_mod_cast h

/-- Lower bound `r · log₂ b ≤ ‖b^r‖₂` (from (F1)). -/
theorem logb_le_C2_pow {b r : ℕ} (hb : 2 ∣ b) (hb2 : 2 ≤ b) (hr : 1 ≤ r) :
    (r : ℝ) * Real.logb 2 b ≤ (C2 (b ^ r) : ℝ) := by
  have h := le_pow_C2 (n := b ^ r) (dvd_pow hb (by omega))
    (le_trans hb2 (Nat.le_self_pow (by omega) b))
  have hR : ((b : ℝ)) ^ r ≤ (2 : ℝ) ^ C2 (b ^ r) := by exact_mod_cast h
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  exact h1

theorem limit_bounds {b : ℕ} (hb : 2 ∣ b) (hb2 : 2 ≤ b) (r₀ K : ℕ) (hr₀ : 1 ≤ r₀)
    (hK : C2 (b ^ r₀) ≤ K) :
    ∃ L : ℝ, Tendsto (fun r : ℕ => (C2 (b ^ r) : ℝ) / r) atTop (𝓝 L) ∧
      Real.logb 2 b ≤ L ∧ L ≤ (K : ℝ) / r₀ := by
  have hsub := subadditive_C2_pow hb hb2
  have hbdd : BddBelow (Set.range fun r : ℕ => (C2 (b ^ r) : ℝ) / r) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; positivity⟩
  refine ⟨hsub.lim, hsub.tendsto_lim hbdd, ?_, ?_⟩
  · apply ge_of_tendsto (hsub.tendsto_lim hbdd)
    filter_upwards [eventually_ge_atTop 1] with r hr
    have h := logb_le_C2_pow hb hb2 hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    rw [le_div_iff₀ hrR]
    linarith
  · calc hsub.lim ≤ (C2 (b ^ r₀) : ℝ) / r₀ := hsub.lim_le_div hbdd (by omega)
      _ ≤ (K : ℝ) / r₀ := by
          apply div_le_div_of_nonneg_right (by exact_mod_cast hK) (by positivity)

/-- **Theorem B, limit part (6).** -/
theorem lim_six : ∃ L : ℝ, Tendsto (fun r : ℕ => (C2 (6 ^ r) : ℝ) / r) atTop (𝓝 L) ∧
    Real.logb 2 6 ≤ L ∧ L ≤ 139 / 48 := by
  obtain ⟨L, h1, h2, h3⟩ := limit_bounds (b := 6) (by norm_num) (by norm_num) 48 139
    (by norm_num) (by simpa using C2_six_pow_48k 1 le_rfl)
  exact ⟨L, h1, by exact_mod_cast h2, by norm_num at h3 ⊢; linarith⟩

/-- **Theorem B, limit part (10).** -/
theorem lim_ten : ∃ L : ℝ, Tendsto (fun r : ℕ => (C2 (10 ^ r) : ℝ) / r) atTop (𝓝 L) ∧
    Real.logb 2 10 ≤ L ∧ L ≤ 19 / 5 := by
  obtain ⟨L, h1, h2, h3⟩ := limit_bounds (b := 10) (by norm_num) (by norm_num) 30 114
    (by norm_num) (by simpa using C2_ten_pow_30k 1 le_rfl)
  exact ⟨L, h1, by exact_mod_cast h2, by norm_num at h3 ⊢; linarith⟩

end AxiomIC.Two
