/-
Axiom Research — improved asymptotic upper bound for 6^r (2026-12-01).
Certificate found by experiments/python/ub_search.py (ymax = 16, depth = 3), recorded in
results/AX-IC-0005-certificates.json, converted by scripts/cert_to_lean.py (untrusted;
Lean re-checks value and number of twos by `decide`).  Unconditional.
  ‖2·3^48‖₂ ≤ 91,  ‖6^48‖₂ ≤ 138   ⇒   lim ‖6^r‖₂ / r ≤ 138/48 = 23/8 = 2.875
(improving 139/48 ≈ 2.8958 from Asymptotic.lean / Limits.lean).
-/
import AxiomIC.Two.Limits

namespace AxiomIC.Two

open AxiomIC Filter Topology

/-- An expression for `2 * 3^48` with 91 twos. -/
def cert3_48b : Expr := (.add (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one))))))))))) (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one))))))))) (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one .one))))) (.mul (.add .one (.mul .one (.mul .one (.add .one (.mul .one .one))))) (.add (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one .one)))))))))))))) (.add (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul (.add .one (.mul .one .one)) (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one)))))))) (.add .one (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one .one)))) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one)))))))))))))))))))))) .one)) .one))))))) .one)

theorem cert3_48b_spec : val2 cert3_48b = 2 * 3 ^ 48 ∧ cert3_48b.ones = 91 := by decide

theorem C2_six_pow_48_le_138 : C2 (6 ^ 48) ≤ 138 := by
  have h0 := C2_le_ones cert3_48b
  rw [cert3_48b_spec.1, cert3_48b_spec.2] at h0
  have h := C2_two_pow_mul_le 47 (z := 2 * 3 ^ 48) (by norm_num) (by norm_num)
  have e : 2 ^ 47 * (2 * 3 ^ 48) = 6 ^ 48 := by norm_num
  rw [e] at h
  omega

/-- **lim ‖6^r‖₂ / r exists and lies in [log₂ 6, 23/8].** -/
theorem lim_six_23_8 : ∃ L : ℝ, Tendsto (fun r : ℕ => (C2 (6 ^ r) : ℝ) / r) atTop (𝓝 L) ∧
    Real.logb 2 6 ≤ L ∧ L ≤ 23 / 8 := by
  obtain ⟨L, h1, h2, h3⟩ := limit_bounds (b := 6) (by norm_num) (by norm_num) 48 138
    (by norm_num) C2_six_pow_48_le_138
  refine ⟨L, h1, h2, ?_⟩
  have : ((138 : ℕ) : ℝ) / ((48 : ℕ) : ℝ) = 23 / 8 := by norm_num
  linarith [this ▸ h3]

end AxiomIC.Two
