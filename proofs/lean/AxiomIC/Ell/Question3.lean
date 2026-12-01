/-
Axiom Research — Zhang's Question 3 (INTEGERS 24 (2024) A109, §4), answered positively,
for every l > 1:

  "Let l > 1 and define A_l := {n ∈ lℤ⁺ | ‖l^m·n‖_l = m + ‖n‖_l for all m ≥ 0}.
   … is it true that for every n ∈ lℤ⁺, there exists m₀ ≥ 0 such that l^{m₀}·n ∈ A_l?"

Proof: d(m) := ‖l^m n‖_l − m is a natural number (since ‖l^m n‖_l ≥ m + 1) and is
non-increasing (‖l·x‖_l ≤ ‖x‖_l + 1); take m₀ where d attains its minimum.
(An informal version of this argument appears in the-omega-institute/trureturing #19862;
this is an independent formal proof.)
-/
import AxiomIC.Ell.Basic

namespace AxiomIC.Ell

/-- Zhang's set `A_l`. -/
def A (l : ℕ) : Set ℕ := {n | l ∣ n ∧ 0 < n ∧ ∀ m : ℕ, CL l (l ^ m * n) = m + CL l n}

theorem dvd_pow_mul {l n : ℕ} (hn : l ∣ n) (m : ℕ) : l ∣ l ^ m * n := Dvd.dvd.mul_left hn _

theorem pos_pow_mul {l n : ℕ} (hl : 1 ≤ l) (hpos : 0 < n) (m : ℕ) : 0 < l ^ m * n := by
  exact Nat.mul_pos (pow_pos (by omega) m) hpos

/-- `m + 1 ≤ ‖l^m n‖_l`. -/
theorem succ_le_CL {l n : ℕ} (hl : 2 ≤ l) (hn : l ∣ n) (hpos : 0 < n) (m : ℕ) :
    m + 1 ≤ CL l (l ^ m * n) := by
  have h := le_pow_CL hl (dvd_pow_mul hn m) (pos_pow_mul (by omega) hpos m)
  have hln : l ≤ n := Nat.le_of_dvd hpos hn
  have h2 : l ^ (m + 1) ≤ l ^ CL l (l ^ m * n) := by
    calc l ^ (m + 1) = l ^ m * l := pow_succ l m
      _ ≤ l ^ m * n := Nat.mul_le_mul_left _ hln
      _ ≤ _ := h
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h2

/-- The defect sequence `d m = ‖l^m n‖_l - m` is non-increasing. -/
theorem d_succ_le {l n : ℕ} (hl : 2 ≤ l) (hn : l ∣ n) (hpos : 0 < n) (m : ℕ) :
    CL l (l ^ (m + 1) * n) ≤ CL l (l ^ m * n) + 1 := by
  have := CL_mul_l_le (l := l) (n := l ^ m * n) (by omega) (dvd_pow_mul hn m)
    (pos_pow_mul (by omega) hpos m)
  rwa [show l * (l ^ m * n) = l ^ (m + 1) * n by ring] at this

theorem d_antitone {l n : ℕ} (hl : 2 ≤ l) (hn : l ∣ n) (hpos : 0 < n) {a b : ℕ} (hab : a ≤ b) :
    CL l (l ^ b * n) - b ≤ CL l (l ^ a * n) - a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h1 := d_succ_le hl hn hpos b
    have h2 := succ_le_CL hl hn hpos b
    have h3 := succ_le_CL hl hn hpos (b + 1)
    omega

/-- **Zhang's Question 3: yes.** For every `l > 1` and `n ∈ lℤ⁺` there is `m₀` with
`l^{m₀} n ∈ A_l`. -/
theorem zhang_q3 {l n : ℕ} (hl : 2 ≤ l) (hn : l ∣ n) (hpos : 0 < n) :
    ∃ m₀ : ℕ, l ^ m₀ * n ∈ A l := by
  let d : ℕ → ℕ := fun m => CL l (l ^ m * n) - m
  -- m₀ attains the minimum of d
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, d m₀ ≤ d m := by
    classical
    have hne : (Set.range d).Nonempty := ⟨d 0, 0, rfl⟩
    obtain ⟨m₀, hm⟩ := Nat.sInf_mem hne
    exact ⟨m₀, fun m => hm ▸ Nat.sInf_le ⟨m, rfl⟩⟩
  refine ⟨m₀, dvd_pow_mul hn m₀, pos_pow_mul (by omega) hpos m₀, fun m => ?_⟩
  have e : l ^ m * (l ^ m₀ * n) = l ^ (m + m₀) * n := by rw [pow_add]; ring
  rw [e]
  have h1 : d (m + m₀) ≤ d m₀ := d_antitone hl hn hpos (by omega)
  have h2 := hm₀ (m + m₀)
  have h3 := succ_le_CL hl hn hpos (m + m₀)
  have h4 := succ_le_CL hl hn hpos m₀
  simp only [d] at h1 h2
  omega

end AxiomIC.Ell
