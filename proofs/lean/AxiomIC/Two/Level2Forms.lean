/-
Axiom Research — Zhang's level-≤2 forms (INTEGERS 24 (2024) A109, Theorem 1), in a
gap-parametrized form convenient for proofs, and the binary-weight bound wt ≤ 4.

`Form2 m v` (m = ⌈log₂ v⌉ - 1, i.e. the second band of an expression with m+2 twos):
  L: 2^m + 2^s                              (1 ≤ s ≤ m)          [level 1, incl. 2^(m+1)]
  A: 2^m + 2^(c+g) + 2^c                    (c, g ≥ 1, c+g < m)   [Zhang (a)]
  B: 2^d (2^α + 1)(2^β + 1)                 (d ≥ 2, 1 ≤ α < β, m = d+α+β)  [Zhang (b)]
  C: 2^m + 2^(e+1+g) + 2^(e+1) + 2^e        (e ≥ 2, g ≥ 0, m = e+4+g)      [Zhang (c)]
  D: 135 · 2^(h+3)                          (m = h+10)            [Zhang (d)]
(For C with g = 0 two exponents coincide; this is Zhang's case m₁ = m₂ + 3.)
-/
import AxiomIC.Two.ZhangCor2

namespace AxiomIC.Two

def Form2 (m v : ℕ) : Prop :=
  (∃ s, 1 ≤ s ∧ s ≤ m ∧ v = 2 ^ m + 2 ^ s) ∨
  (∃ c g, 1 ≤ c ∧ 1 ≤ g ∧ c + g < m ∧ v = 2 ^ m + 2 ^ (c + g) + 2 ^ c) ∨
  (∃ d α β, 2 ≤ d ∧ 1 ≤ α ∧ α < β ∧ m = d + α + β ∧ v = 2 ^ d * (2 ^ α + 1) * (2 ^ β + 1)) ∨
  (∃ e g, 2 ≤ e ∧ m = e + 4 + g ∧ v = 2 ^ m + 2 ^ (e + 1 + g) + 2 ^ (e + 1) + 2 ^ e) ∨
  (∃ h, m = h + 10 ∧ v = 135 * 2 ^ (h + 3))

/-- Binary weight is subadditive. -/
theorem wt_add_le : ∀ n a b, a + b ≤ n → wt (a + b) ≤ wt a + wt b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab
  rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos (a' + b') with h0 | hpos
    · have : a' = 0 := by omega
      have : b' = 0 := by omega
      subst_vars; simp [wt_zero]
    rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring, wt_double, wt_double, wt_double]
    exact ih (a' + b') (by omega) a' b' le_rfl
  · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring, wt_double_add_one, wt_double,
      wt_double_add_one]
    have := ih (a' + b') (by omega) a' b' le_rfl
    omega
  · rw [show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by ring, wt_double_add_one, wt_double,
      wt_double_add_one]
    have := ih (a' + b') (by omega) a' b' le_rfl
    omega
  · rw [show 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + b' + 1) by ring, wt_double,
      wt_double_add_one, wt_double_add_one]
    have h1 := ih (a' + b' + 1) (by omega) (a' + b') 1 le_rfl
    have h2 := ih (a' + b') (by omega) a' b' le_rfl
    have h3 : wt 1 = 1 := by rw [wt_eq_wtF (f := 2) (by norm_num)]; rfl
    omega

theorem wt_add_le' (a b : ℕ) : wt (a + b) ≤ wt a + wt b := wt_add_le (a + b) a b le_rfl

theorem wt_le_four_of_form2 {m v : ℕ} (h : Form2 m v) : wt v ≤ 4 := by
  have p := wt_two_pow
  rcases h with ⟨s, -, -, rfl⟩ | ⟨c, g, -, -, -, rfl⟩ | ⟨d, α, β, -, -, -, -, rfl⟩ |
    ⟨e, g, -, -, rfl⟩ | ⟨h, -, rfl⟩
  · have := wt_add_le' (2 ^ m) (2 ^ s); rw [p, p] at this; omega
  · have h1 := wt_add_le' (2 ^ m + 2 ^ (c + g)) (2 ^ c)
    have h2 := wt_add_le' (2 ^ m) (2 ^ (c + g))
    rw [p] at h1; rw [p, p] at h2; omega
  · have e : 2 ^ d * (2 ^ α + 1) * (2 ^ β + 1) =
        2 ^ (d + α + β) + 2 ^ (d + β) + 2 ^ (d + α) + 2 ^ d := by ring
    rw [e]
    have h1 := wt_add_le' (2 ^ (d + α + β) + 2 ^ (d + β) + 2 ^ (d + α)) (2 ^ d)
    have h2 := wt_add_le' (2 ^ (d + α + β) + 2 ^ (d + β)) (2 ^ (d + α))
    have h3 := wt_add_le' (2 ^ (d + α + β)) (2 ^ (d + β))
    rw [p] at h1 h2; rw [p, p] at h3; omega
  · have h1 := wt_add_le' (2 ^ m + 2 ^ (e + 1 + g) + 2 ^ (e + 1)) (2 ^ e)
    have h2 := wt_add_le' (2 ^ m + 2 ^ (e + 1 + g)) (2 ^ (e + 1))
    have h3 := wt_add_le' (2 ^ m) (2 ^ (e + 1 + g))
    rw [p] at h1 h2; rw [p, p] at h3; omega
  · rw [mul_comm, wt_pow_mul, wt_eq_wtF (f := 8) (by norm_num)]; decide

/-- `Form2` is preserved by multiplying by a power of two. -/
theorem form2_shift {m v : ℕ} (a : ℕ) (h : Form2 m v) : Form2 (m + a) (2 ^ a * v) := by
  rcases h with ⟨s, h1, h2, rfl⟩ | ⟨c, g, h1, h2, h3, rfl⟩ | ⟨d, α, β, h1, h2, h3, h4, rfl⟩ |
    ⟨e, g, h1, h2, rfl⟩ | ⟨h, h1, rfl⟩
  · exact Or.inl ⟨s + a, by omega, by omega, by ring⟩
  · exact Or.inr (Or.inl ⟨c + a, g, by omega, h2, by omega, by ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨d + a, α, β, by omega, h2, h3, by omega, by ring⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e + a, g, by omega, by omega, by subst h2; ring⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h + a, by omega, by ring⟩)))

end AxiomIC.Two
