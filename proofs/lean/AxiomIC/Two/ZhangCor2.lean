/-
Axiom Research — an independent proof of Zhang's Corollary 2 (INTEGERS 24 (2024) A109),
in the weight form used as the hypothesis `ZhangCor2`:

  if n is even and wt n ≥ 3, then 2n ≤ 2^‖n‖₂   (i.e. ‖n‖₂ ≥ log₂ n + 1).

Key lemma (`top_band`): an expression with k twos whose value v satisfies 2^k < 2v has
v = 2^k or v = 2^(k-1) + 2^c with 1 ≤ c ≤ k-2.  Written from scratch (no code reused).
-/
import AxiomIC.Two.Thm2Ext

namespace AxiomIC.Two

open AxiomIC

theorem val2_of_ones_one {e : Expr} (h : e.ones = 1) : val2 e = 2 := by
  cases e with
  | one => rfl
  | add a b => have := a.one_le_ones; have := b.one_le_ones; simp [Expr.ones] at h; omega
  | mul a b => have := a.one_le_ones; have := b.one_le_ones; simp [Expr.ones] at h; omega

/-- The two shapes of a value in the top band. -/
def TopForm (k v : ℕ) : Prop := v = 2 ^ k ∨ ∃ c, 1 ≤ c ∧ c + 2 ≤ k ∧ v = 2 ^ (k - 1) + 2 ^ c

theorem pow_sub_one_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- Product of two "non-power" top-band values: the band condition forces `c = i-2`,
`d = j-2`.  Stated with `i = c + 2 + α`, `j = d + 2 + β`. -/
theorem mul_band_aux (α β : ℕ)
    (h : 2 ^ (α + β + 4) < 2 * ((2 ^ (α + 1) + 1) * (2 ^ (β + 1) + 1))) : α = 0 ∧ β = 0 := by
  have hA : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have e1 : 2 ^ (α + β + 4) = 16 * (2 ^ α * 2 ^ β) := by ring
  have e2 : 2 ^ (α + 1) = 2 * 2 ^ α := by ring
  have e3 : 2 ^ (β + 1) = 2 * 2 ^ β := by ring
  rw [e1, e2, e3] at h
  constructor
  · by_contra hα
    have : 2 ≤ 2 ^ α := two_le_two_pow (by omega)
    nlinarith
  · by_contra hβ
    have : 2 ≤ 2 ^ β := two_le_two_pow (by omega)
    nlinarith

theorem top_band (e : Expr) (h : 2 ^ e.ones < 2 * val2 e) : TopForm e.ones (val2 e) := by
  induction e with
  | one => left; rfl
  | add a b iha ihb =>
    simp only [Expr.ones, val2] at h ⊢
    have hx := val2_le_pow a
    have hy := val2_le_pow b
    have ha1 := a.one_le_ones
    have hb1 := b.one_le_ones
    have hxe := two_dvd_val2 a
    have hye := two_dvd_val2 b
    -- if both have ≥ 2 leaves the sum is too small
    rcases Nat.lt_or_ge a.ones 2 with ha | ha
    · -- a is a single leaf: val a = 2
      have hva : val2 a = 2 := val2_of_ones_one (by omega)
      have hao : a.ones = 1 := by omega
      rw [hva, hao] at h ⊢
      -- 2^(1+j) < 2(2 + y), y ≤ 2^j, y even  ⇒  y = 2^j
      have hpow : 2 ^ (1 + b.ones) = 2 * 2 ^ b.ones := by ring
      rw [hpow] at h
      have hy2 : val2 b = 2 ^ b.ones := by
        have : 2 ∣ 2 ^ b.ones := dvd_pow_self 2 (by omega)
        omega
      rw [hy2]
      rcases Nat.lt_or_ge b.ones 2 with hb | hb
      · left; have : b.ones = 1 := by omega
        rw [this]; norm_num
      · right
        refine ⟨1, le_rfl, by omega, ?_⟩
        rw [show 1 + b.ones - 1 = b.ones by omega]; ring
    rcases Nat.lt_or_ge b.ones 2 with hb | hb
    · have hvb : val2 b = 2 := val2_of_ones_one (by omega)
      have hbo : b.ones = 1 := by omega
      rw [hvb, hbo] at h ⊢
      have hpow : 2 ^ (a.ones + 1) = 2 * 2 ^ a.ones := by ring
      rw [hpow] at h
      have hx2 : val2 a = 2 ^ a.ones := by
        have : 2 ∣ 2 ^ a.ones := dvd_pow_self 2 (by omega)
        omega
      rw [hx2]
      right
      refine ⟨1, le_rfl, by omega, ?_⟩
      rw [show a.ones + 1 - 1 = a.ones by omega]; ring
    · exfalso
      have hi : 4 ≤ 2 ^ a.ones := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a.ones := Nat.pow_le_pow_right (by norm_num) ha
      have hj : 4 ≤ 2 ^ b.ones := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b.ones := Nat.pow_le_pow_right (by norm_num) hb
      rw [pow_add] at h
      nlinarith
  | mul a b iha ihb =>
    simp only [Expr.ones, val2] at h ⊢
    have hx := val2_le_pow a
    have hy := val2_le_pow b
    have hxpos := two_le_val2 a
    have hypos := two_le_val2 b
    rw [pow_add] at h
    -- both factors are in their top bands
    have ha : 2 ^ a.ones < 2 * val2 a := by
      by_contra hc; push Not at hc
      have : 2 * (val2 a * val2 b) ≤ 2 ^ a.ones * 2 ^ b.ones := by nlinarith
      omega
    have hb : 2 ^ b.ones < 2 * val2 b := by
      by_contra hc; push Not at hc
      have : 2 * (val2 a * val2 b) ≤ 2 ^ a.ones * 2 ^ b.ones := by nlinarith
      omega
    rcases iha ha with hxa | ⟨c, hc1, hc2, hxa⟩ <;> rcases ihb hb with hyb | ⟨d, hd1, hd2, hyb⟩
    · left; rw [hxa, hyb, pow_add]
    · right
      refine ⟨a.ones + d, by omega, by omega, ?_⟩
      rw [hxa, hyb, show a.ones + b.ones - 1 = a.ones + (b.ones - 1) by omega, pow_add, pow_add]
      ring
    · right
      refine ⟨c + b.ones, by omega, by omega, ?_⟩
      rw [hxa, hyb, show a.ones + b.ones - 1 = (a.ones - 1) + b.ones by omega, pow_add, pow_add]
      ring
    · -- both non-powers: the band condition forces c = i-2, d = j-2
      obtain ⟨α, hα⟩ : ∃ α, a.ones = c + 2 + α := ⟨a.ones - (c + 2), by omega⟩
      obtain ⟨β, hβ⟩ : ∃ β, b.ones = d + 2 + β := ⟨b.ones - (d + 2), by omega⟩
      have hxv : val2 a = 2 ^ c * (2 ^ (α + 1) + 1) := by
        rw [hxa, hα, show c + 2 + α - 1 = c + (α + 1) by omega, pow_add]; ring
      have hyv : val2 b = 2 ^ d * (2 ^ (β + 1) + 1) := by
        rw [hyb, hβ, show d + 2 + β - 1 = d + (β + 1) by omega, pow_add]; ring
      have hband : 2 ^ (α + β + 4) < 2 * ((2 ^ (α + 1) + 1) * (2 ^ (β + 1) + 1)) := by
        have hcd : 0 < 2 ^ (c + d) := by positivity
        have h' : 2 ^ (c + d) * 2 ^ (α + β + 4) <
            2 ^ (c + d) * (2 * ((2 ^ (α + 1) + 1) * (2 ^ (β + 1) + 1))) := by
          calc 2 ^ (c + d) * 2 ^ (α + β + 4) = 2 ^ a.ones * 2 ^ b.ones := by
                rw [hα, hβ, ← pow_add, ← pow_add]; congr 1; ring
            _ < 2 * (val2 a * val2 b) := h
            _ = 2 ^ (c + d) * (2 * ((2 ^ (α + 1) + 1) * (2 ^ (β + 1) + 1))) := by
                rw [hxv, hyv, pow_add]; ring
        exact Nat.lt_of_mul_lt_mul_left h'
      obtain ⟨rfl, rfl⟩ := mul_band_aux α β hband
      right
      refine ⟨c + d, by omega, by omega, ?_⟩
      rw [hxv, hyv, hα, hβ, show c + 2 + 0 + (d + 2 + 0) - 1 = (c + d) + 3 by omega]
      ring

theorem wt_two_pow (k : ℕ) : wt (2 ^ k) = 1 := by
  have := wt_pow_mul k 1
  rw [mul_one] at this
  rw [this, wt_eq_wtF (f := 1) (by norm_num)]; rfl

theorem wt_two_pow_add_two_pow {p c : ℕ} (hcp : c < p) : wt (2 ^ p + 2 ^ c) = 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = c + (t + 1) := ⟨p - c - 1, by omega⟩
  have : 2 ^ (c + (t + 1)) + 2 ^ c = 2 ^ c * (2 ^ (t + 1) * 1 + 1) := by ring
  rw [this, wt_pow_mul, wt_shift_add (t + 1) 1 1 (Nat.one_lt_two_pow (by omega)),
    wt_eq_wtF (f := 1) (by norm_num)]
  rfl

theorem wt_le_two_of_topForm {k v : ℕ} (h : TopForm k v) : wt v ≤ 2 := by
  rcases h with rfl | ⟨c, hc1, hc2, rfl⟩
  · rw [wt_two_pow]; omega
  · rw [wt_two_pow_add_two_pow (by omega)]

/-- **Zhang's Corollary 2**, proved (removes the hypothesis `ZhangCor2`). -/
theorem zhangCor2_holds : ZhangCor2 := by
  intro n hn hpos hw
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, hc⟩ := C2_spec hn (by obtain ⟨t, rfl⟩ := hn; omega)
  have hband : 2 ^ e.ones < 2 * val2 e := by rw [he, hc]; exact hlt
  have := wt_le_two_of_topForm (top_band e hband)
  rw [he] at this
  omega

end AxiomIC.Two

namespace AxiomIC.Two

/-- **AX-IC-0004 (6)**, now assuming only Zhang's Corollary 4. -/
theorem C2_two_pow_mul_six_pow_cor4 (h4 : ZhangCor4) (m r : ℕ) (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    C2 (2 ^ m * 6 ^ r) = m + 3 * r :=
  C2_two_pow_mul_six_pow zhangCor2_holds h4 m r hr1 hr9

/-- **AX-IC-0004 (10)**, now assuming only Zhang's Corollary 4. -/
theorem C2_two_pow_mul_ten_pow_cor4 (h4 : ZhangCor4) (m r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    C2 (2 ^ m * 10 ^ r) = m + 4 * r :=
  C2_two_pow_mul_ten_pow zhangCor2_holds h4 m r hr1 hr5

end AxiomIC.Two
