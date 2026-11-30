/-
Axiom Research — improved asymptotic upper bounds (AX-IC-0005, strengthened).
Certificates found by the heuristic search experiments/python/ub_search.py and transcribed
mechanically from results/AX-IC-0005-certificates.json.  Unconditional.
  ‖6^(48k)‖₂ ≤ 139k   ⇒   lim ‖6^r‖₂ / r ≤ 139/48 ≈ 2.8958
  ‖10^(30k)‖₂ ≤ 114k  ⇒   lim ‖10^r‖₂ / r ≤ 114/30 = 3.8
-/
import AxiomIC.Two.Conj2Disproof

namespace AxiomIC.Two

open AxiomIC

/-- An expression for `2 * 3^48` with 92 twos. -/
def cert3_48 : Expr := (.add (.mul .one (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one))))))))))) (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one))))))))) (.mul (.add .one (.mul (.add .one (.mul .one (.mul .one .one))) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one .one))) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one))))))))))))))))))))))) (.add .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one)))))))) (.add .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul (.add .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one)))))) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one .one))))))))))))))))))))))))))) .one)

/-- An expression for `2 * 5^30` with 85 twos. -/
def cert5_30 : Expr := (.add (.mul .one (.mul .one (.mul (.add (.mul (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one .one)))))))))))) (.mul (.add .one (.mul .one (.mul .one (.mul .one .one)))) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.add .one (.mul .one (.mul .one .one)))))))))))))))))))))))) .one) (.add (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one (.add .one (.mul .one (.mul (.add .one (.mul .one .one)) (.add .one (.mul .one (.mul .one (.mul .one (.mul .one (.mul .one .one)))))))))))))))))))))))))))))))))))) .one)))) .one)

theorem cert3_48_spec : val2 cert3_48 = 2 * 3 ^ 48 ∧ cert3_48.ones = 92 := by decide

theorem cert5_30_spec : val2 cert5_30 = 2 * 5 ^ 30 ∧ cert5_30.ones = 85 := by decide

theorem C2_six_pow_48 : C2 (6 ^ 48) ≤ 139 := by
  have h0 := C2_le_ones cert3_48
  rw [cert3_48_spec.1, cert3_48_spec.2] at h0
  have h := C2_two_pow_mul_le 47 (z := 2 * 3 ^ 48) (by norm_num) (by norm_num)
  have e : 2 ^ 47 * (2 * 3 ^ 48) = 6 ^ 48 := by norm_num
  rw [e] at h
  omega

theorem C2_ten_pow_30 : C2 (10 ^ 30) ≤ 114 := by
  have h0 := C2_le_ones cert5_30
  rw [cert5_30_spec.1, cert5_30_spec.2] at h0
  have h := C2_two_pow_mul_le 29 (z := 2 * 5 ^ 30) (by norm_num) (by norm_num)
  have e : 2 ^ 29 * (2 * 5 ^ 30) = 10 ^ 30 := by norm_num
  rw [e] at h
  omega

theorem C2_six_pow_48k (k : ℕ) (hk : 1 ≤ k) : C2 (6 ^ (48 * k)) ≤ 139 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := C2_mul_pow_le (z := 6 ^ 48) (w := 6 ^ 48) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) j
  rw [← pow_mul, ← pow_add] at h
  have e : 48 + 48 * j = 48 * (j + 1) := by ring
  rw [e] at h
  have := C2_six_pow_48
  have h5 : j * C2 (6 ^ 48) ≤ j * 139 := Nat.mul_le_mul_left j this
  nlinarith

theorem C2_ten_pow_30k (k : ℕ) (hk : 1 ≤ k) : C2 (10 ^ (30 * k)) ≤ 114 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := C2_mul_pow_le (z := 10 ^ 30) (w := 10 ^ 30) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) j
  rw [← pow_mul, ← pow_add] at h
  have e : 30 + 30 * j = 30 * (j + 1) := by ring
  rw [e] at h
  have := C2_ten_pow_30
  have h5 : j * C2 (10 ^ 30) ≤ j * 114 := Nat.mul_le_mul_left j this
  nlinarith

end AxiomIC.Two
