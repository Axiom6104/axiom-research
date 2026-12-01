/-
Axiom Research — the hard product case of Zhang's level-2 classification:
a top-band non-power factor 2^c (2^t + 1) (c, t ≥ 1) times a second-band value y.
If (2^t + 1) y > 2^(t+m'+1) (the band condition), the product is again a level-2 form.
-/
import AxiomIC.Two.Level2Forms

namespace AxiomIC.Two

theorem pow_ge_of_le {k n : ℕ} (h : k ≤ n) : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h

theorem hard_L {c t m' s : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s ≤ m')
    (hband : 2 ^ (t + m' + 1) < (2 ^ t + 1) * (2 ^ m' + 2 ^ s)) :
    Form2 (c + t + 1 + m') (2 ^ c * (2 ^ t + 1) * (2 ^ m' + 2 ^ s)) := by
  obtain ⟨g, rfl⟩ : ∃ g, m' = s + g := ⟨m' - s, by omega⟩
  have eb : (2 ^ t + 1) * (2 ^ (s + g) + 2 ^ s) = 2 ^ s * ((2 ^ t + 1) * (2 ^ g + 1)) := by ring
  have el : 2 ^ (t + (s + g) + 1) = 2 ^ s * (2 * 2 ^ t * 2 ^ g) := by ring
  rw [eb, el] at hband
  have hb := Nat.lt_of_mul_lt_mul_left hband
  have hT : 2 ≤ 2 ^ t := two_le_two_pow ht
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Or.inl ⟨c + s + 1, by omega, by omega, by ring⟩
  · have hG : 2 ≤ 2 ^ g := two_le_two_pow hg
    have ht1 : t = 1 := by
      by_contra h
      have : 4 ≤ 2 ^ t := by simpa using pow_ge_of_le (show 2 ≤ t by omega)
      nlinarith
    subst ht1
    have hg1 : g = 1 := by
      by_contra h
      have : 4 ≤ 2 ^ g := by simpa using pow_ge_of_le (show 2 ≤ g by omega)
      norm_num at hb
      nlinarith
    subst hg1
    exact Or.inl ⟨c + s, by omega, by omega, by ring⟩

theorem hard_A {c t m' a g : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hlt : a + g < m')
    (hband : 2 ^ (t + m' + 1) < (2 ^ t + 1) * (2 ^ m' + 2 ^ (a + g) + 2 ^ a)) :
    Form2 (c + t + 1 + m') (2 ^ c * (2 ^ t + 1) * (2 ^ m' + 2 ^ (a + g) + 2 ^ a)) := by
  obtain ⟨g1, hg1, rfl⟩ : ∃ g1, 1 ≤ g1 ∧ m' = a + g + g1 := ⟨m' - (a + g), by omega, by omega⟩
  have eb : (2 ^ t + 1) * (2 ^ (a + g + g1) + 2 ^ (a + g) + 2 ^ a) =
      2 ^ a * ((2 ^ t + 1) * (2 ^ g * 2 ^ g1 + 2 ^ g + 1)) := by ring
  have el : 2 ^ (t + (a + g + g1) + 1) = 2 ^ a * (2 * 2 ^ t * (2 ^ g * 2 ^ g1)) := by ring
  rw [eb, el] at hband
  have hb := Nat.lt_of_mul_lt_mul_left hband
  have hT : 2 ≤ 2 ^ t := two_le_two_pow ht
  have hG : 2 ≤ 2 ^ g := two_le_two_pow hg
  have hY : 2 ≤ 2 ^ g1 := two_le_two_pow hg1
  rcases Nat.lt_or_ge g1 2 with hg1' | hg1'
  · -- g1 = 1
    have : g1 = 1 := by omega
    subst this
    norm_num at hb
    rcases Nat.lt_or_ge t 2 with ht2 | ht2
    · -- t = 1: result is a C-form (free parameter g)
      have : t = 1 := by omega
      subst this
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨c + a, g', by omega, by ring, by ring⟩)))
    · rcases Nat.lt_or_ge t 3 with ht3 | ht3
      · have : t = 2 := by omega
        subst this
        norm_num at hb
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · have : g = 1 := by omega
          subst this
          exact Or.inr (Or.inl ⟨c + a, 1, by omega, by norm_num, by omega, by ring⟩)
        · rcases Nat.lt_or_ge g 3 with hg3 | hg3
          · have : g = 2 := by omega
            subst this
            exact Or.inl ⟨c + a, by omega, by omega, by ring⟩
          · exfalso
            have : 8 ≤ 2 ^ g := by simpa using pow_ge_of_le hg3
            nlinarith
      · exfalso
        have : 8 ≤ 2 ^ t := by simpa using pow_ge_of_le ht3
        nlinarith
  · rcases Nat.lt_or_ge g1 3 with hg13 | hg13
    · -- g1 = 2: only t = 1, g = 1
      have : g1 = 2 := by omega
      subst this
      norm_num at hb
      have ht1 : t = 1 := by
        by_contra h
        have : 4 ≤ 2 ^ t := by simpa using pow_ge_of_le (show 2 ≤ t by omega)
        nlinarith
      subst ht1
      have hg1e : g = 1 := by
        by_contra h
        have : 4 ≤ 2 ^ g := by simpa using pow_ge_of_le (show 2 ≤ g by omega)
        norm_num at hb
        nlinarith
      subst hg1e
      exact Or.inl ⟨c + a, by omega, by omega, by ring⟩
    · exfalso
      have : 8 ≤ 2 ^ g1 := by simpa using pow_ge_of_le hg13
      have p1 : 2 ^ t * 2 ^ g * 8 ≤ 2 ^ t * 2 ^ g * 2 ^ g1 := Nat.mul_le_mul_left _ this
      have p2 : 2 * (2 ^ g * 2 ^ g1) ≤ 2 ^ t * (2 ^ g * 2 ^ g1) := Nat.mul_le_mul_right _ hT
      have p3 : 2 * 2 ^ g ≤ 2 ^ t * 2 ^ g := Nat.mul_le_mul_right _ hT
      have p4 : 2 ^ g * 8 ≤ 2 ^ g * 2 ^ g1 := Nat.mul_le_mul_left _ this
      have p5 : 2 * 2 ^ t ≤ 2 ^ t * 2 ^ g := by nlinarith
      nlinarith

theorem hard_B {c t d α β : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hd : 2 ≤ d) (hα : 1 ≤ α)
    (hαβ : α < β)
    (hband : 2 ^ (t + (d + α + β) + 1) < (2 ^ t + 1) * (2 ^ d * (2 ^ α + 1) * (2 ^ β + 1))) :
    Form2 (c + t + 1 + (d + α + β)) (2 ^ c * (2 ^ t + 1) * (2 ^ d * (2 ^ α + 1) * (2 ^ β + 1))) := by
  have eb : (2 ^ t + 1) * (2 ^ d * (2 ^ α + 1) * (2 ^ β + 1)) =
      2 ^ d * ((2 ^ t + 1) * ((2 ^ α + 1) * (2 ^ β + 1))) := by ring
  have el : 2 ^ (t + (d + α + β) + 1) = 2 ^ d * (2 * 2 ^ t * (2 ^ α * 2 ^ β)) := by ring
  rw [eb, el] at hband
  have hb := Nat.lt_of_mul_lt_mul_left hband
  have hT : 2 ≤ 2 ^ t := two_le_two_pow ht
  have hA : 2 ≤ 2 ^ α := two_le_two_pow hα
  have hB : 4 ≤ 2 ^ β := by simpa using pow_ge_of_le (show 2 ≤ β by omega)
  have hAB : 2 * 2 ^ α ≤ 2 ^ β := by
    have := pow_ge_of_le (show α + 1 ≤ β by omega); rw [pow_succ] at this; linarith
  rcases Nat.lt_or_ge α 2 with hα2 | hα2
  · -- α = 1
    have : α = 1 := by omega
    subst this
    norm_num at hb
    rcases Nat.lt_or_ge t 2 with ht2 | ht2
    · -- t = 1: β free; result 2^(c+d) * 9 * (2^β + 1)
      have : t = 1 := by omega
      subst this
      rcases Nat.lt_or_ge β 3 with hβ3 | hβ3
      · have : β = 2 := by omega
        subst this
        exact Or.inr (Or.inr (Or.inl ⟨c + d, 2, 3, by omega, by norm_num, by norm_num, by ring,
          by ring⟩))
      · rcases Nat.lt_or_ge β 4 with hβ4 | hβ4
        · have : β = 3 := by omega
          subst this
          exact Or.inr (Or.inl ⟨c + d, 4, by omega, by norm_num, by omega, by ring⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c + d, 3, β, by omega, by norm_num, by omega, by ring,
            by ring⟩))
    · rcases Nat.lt_or_ge t 3 with ht3 | ht3
      · have : t = 2 := by omega
        subst this
        norm_num at hb
        rcases Nat.lt_or_ge β 3 with hβ3 | hβ3
        · have : β = 2 := by omega
          subst this
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c + d, 2, by omega, by ring, by ring⟩)))
        · rcases Nat.lt_or_ge β 4 with hβ4 | hβ4
          · have : β = 3 := by omega
            subst this
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c + d - 3, by omega, by
              rw [show c + d - 3 + 3 = c + d by omega]; ring⟩)))
          · exfalso
            have : 16 ≤ 2 ^ β := by simpa using pow_ge_of_le hβ4
            nlinarith
      · rcases Nat.lt_or_ge t 4 with ht4 | ht4
        · have : t = 3 := by omega
          subst this
          norm_num at hb
          have hβ2 : β = 2 := by
            by_contra h
            have : 8 ≤ 2 ^ β := by simpa using pow_ge_of_le (show 3 ≤ β by omega)
            nlinarith
          subst hβ2
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c + d - 3, by omega, by
            rw [show c + d - 3 + 3 = c + d by omega]; ring⟩)))
        · exfalso
          have : 16 ≤ 2 ^ t := by simpa using pow_ge_of_le ht4
          nlinarith
  · -- α ≥ 2: only t = 1, α = 2, β = 3 (the D-form 135)
    have hA4 : 4 ≤ 2 ^ α := by simpa using pow_ge_of_le hα2
    have ht1 : t = 1 := by
      by_contra h
      have hT4 : 4 ≤ 2 ^ t := by simpa using pow_ge_of_le (show 2 ≤ t by omega)
      have q1 : 4 * 2 ^ β ≤ 2 ^ α * 2 ^ β := Nat.mul_le_mul_right _ hA4
      have q2 : (2 ^ α + 1) * (2 ^ β + 1) ≤ 2 ^ α * 2 ^ β + 2 * 2 ^ β := by nlinarith
      have q3 : (2 ^ t + 1) * ((2 ^ α + 1) * (2 ^ β + 1)) ≤
          (2 ^ t + 1) * (2 ^ α * 2 ^ β + 2 * 2 ^ β) := Nat.mul_le_mul_left _ q2
      have q4 : 4 * (2 ^ α * 2 ^ β + 2 * 2 ^ β) ≤ 6 * (2 ^ α * 2 ^ β) := by nlinarith
      have q5 : (2 ^ t + 1) * (4 * (2 ^ α * 2 ^ β + 2 * 2 ^ β)) ≤
          (2 ^ t + 1) * (6 * (2 ^ α * 2 ^ β)) := Nat.mul_le_mul_left _ q4
      nlinarith
    subst ht1
    norm_num at hb
    have hα2' : α = 2 := by
      by_contra h
      have : 8 ≤ 2 ^ α := by simpa using pow_ge_of_le (show 3 ≤ α by omega)
      nlinarith
    subst hα2'
    norm_num at hb
    have hβ3 : β = 3 := by
      by_contra h
      have : 16 ≤ 2 ^ β := by simpa using pow_ge_of_le (show 4 ≤ β by omega)
      nlinarith
    subst hβ3
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c + d - 3, by omega, by
      rw [show c + d - 3 + 3 = c + d by omega]; ring⟩)))

theorem hard_C {t e g : ℕ} (ht : 1 ≤ t)
    (hband : 2 ^ (t + (e + 4 + g) + 1) <
      (2 ^ t + 1) * (2 ^ (e + 4 + g) + 2 ^ (e + 1 + g) + 2 ^ (e + 1) + 2 ^ e)) : False := by
  have eb : (2 ^ t + 1) * (2 ^ (e + 4 + g) + 2 ^ (e + 1 + g) + 2 ^ (e + 1) + 2 ^ e) =
      2 ^ e * ((2 ^ t + 1) * (18 * 2 ^ g + 3)) := by ring
  have el : 2 ^ (t + (e + 4 + g) + 1) = 2 ^ e * (32 * 2 ^ t * 2 ^ g) := by ring
  rw [eb, el] at hband
  have hb := Nat.lt_of_mul_lt_mul_left hband
  have hT : 2 ≤ 2 ^ t := two_le_two_pow ht
  have hG : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  nlinarith

theorem hard_D {t h : ℕ} (ht : 1 ≤ t)
    (hband : 2 ^ (t + (h + 10) + 1) < (2 ^ t + 1) * (135 * 2 ^ (h + 3))) : False := by
  have eb : (2 ^ t + 1) * (135 * 2 ^ (h + 3)) = 2 ^ h * (1080 * (2 ^ t + 1)) := by ring
  have el : 2 ^ (t + (h + 10) + 1) = 2 ^ h * (2048 * 2 ^ t) := by ring
  rw [eb, el] at hband
  have hb := Nat.lt_of_mul_lt_mul_left hband
  have hT : 2 ≤ 2 ^ t := two_le_two_pow ht
  nlinarith

/-- **Hard product case.** -/
theorem hard_product {c t m' y : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hy : Form2 m' y)
    (hband : 2 ^ (t + m' + 1) < (2 ^ t + 1) * y) :
    Form2 (c + t + 1 + m') (2 ^ c * (2 ^ t + 1) * y) := by
  rcases hy with ⟨s, h1, h2, rfl⟩ | ⟨a, g, h1, h2, h3, rfl⟩ | ⟨d, α, β, h1, h2, h3, h4, rfl⟩ |
    ⟨e, g, h1, h2, rfl⟩ | ⟨h, h1, rfl⟩
  · exact hard_L hc ht h1 h2 hband
  · exact hard_A hc ht h1 h2 h3 hband
  · subst h4; exact hard_B hc ht h1 h2 h3 hband
  · subst h2; exact (hard_C ht hband).elim
  · subst h1; exact (hard_D ht hband).elim

end AxiomIC.Two
