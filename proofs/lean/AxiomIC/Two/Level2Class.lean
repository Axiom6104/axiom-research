/-
Axiom Research — Zhang's level-2 classification (the direction needed for Corollary 4),
proved from scratch: an expression with k twos and value v with 2^k < 4v has
  TopForm k v   (v = 2^k or 2^(k-1) + 2^c), or
  k = m + 2, 2v ≤ 2^k and Form2 m v.
Consequently `ZhangCor4` holds (weight ≥ 5 ⇒ 4n ≤ 2^‖n‖₂).
-/
import AxiomIC.Two.Level2Hard

namespace AxiomIC.Two

open AxiomIC

def Band (k v : ℕ) : Prop := TopForm k v ∨ ∃ m, k = m + 2 ∧ 2 * v ≤ 2 ^ k ∧ Form2 m v

theorem val2_of_ones_two {e : Expr} (h : e.ones = 2) : val2 e = 4 := by
  cases e with
  | one => simp [Expr.ones] at h
  | add a b =>
    have ha := a.one_le_ones; have hb := b.one_le_ones
    simp only [Expr.ones] at h
    simp [val2, val2_of_ones_one (show a.ones = 1 by omega), val2_of_ones_one (show b.ones = 1 by omega)]
  | mul a b =>
    have ha := a.one_le_ones; have hb := b.one_le_ones
    simp only [Expr.ones] at h
    simp [val2, val2_of_ones_one (show a.ones = 1 by omega), val2_of_ones_one (show b.ones = 1 by omega)]

theorem topForm_gt {k v : ℕ} (hk : 1 ≤ k) (h : TopForm k v) : 2 ^ k < 2 * v := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases h with rfl | ⟨c, -, -, rfl⟩
  · rw [pow_succ]; have : 0 < 2 ^ k' := by positivity
    omega
  · rw [show k' + 1 - 1 = k' by omega, pow_succ]
    have : 0 < 2 ^ c := by positivity
    omega

/-- Sum case: the summand `y` has 1 or 2 leaves. -/
theorem sum_small {x y i j : ℕ} (hj : j = 1 ∨ j = 2) (hy : y = 2 * j) (hxe : 2 ∣ x)
    (hx2 : 2 ≤ x) (hxle : x ≤ 2 ^ i)
    (hxtop : 2 ^ i < 2 * x → TopForm i x)
    (hlo : 2 ^ (i + j) < 4 * (x + y)) (hhi : 2 * (x + y) ≤ 2 ^ (i + j)) :
    ∃ m, i + j = m + 2 ∧ Form2 m (x + y) := by
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp at hxle; omega
    · exact h
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hp : 2 ^ (i' + 1) = 2 * 2 ^ i' := by ring
  rcases hj with rfl | rfl
  · -- y = 2, k = i' + 2, m = i'
    subst hy
    refine ⟨i', by ring, ?_⟩
    rw [show i' + 1 + 1 = i' + 2 by ring, show 2 ^ (i' + 2) = 4 * 2 ^ i' by ring] at hlo hhi
    by_cases htop : 2 ^ (i' + 1) < 2 * x
    · rcases hxtop htop with rfl | ⟨c, hc1, hc2, rfl⟩
      · rw [hp] at hhi; omega
      · rw [show i' + 1 - 1 = i' by omega] at hhi ⊢
        rcases Nat.lt_or_ge c 2 with hc | hc
        · have : c = 1 := by omega
          subst this
          exact Or.inl ⟨2, by omega, by omega, by ring⟩
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
          exact Or.inr (Or.inl ⟨1, c' + 1, by omega, by omega, by omega, by ring⟩)
    · push Not at htop
      rw [hp] at htop
      have hi' : 1 ≤ i' := by
        rcases Nat.eq_zero_or_pos i' with rfl | h
        · simp at htop hlo; omega
        · exact h
      have hev : 2 ∣ 2 ^ i' := dvd_pow_self 2 (by omega)
      have hx : x = 2 ^ i' := by omega
      subst hx
      exact Or.inl ⟨1, by omega, hi', by ring⟩
  · -- y = 4, k = i' + 3, m = i' + 1
    subst hy
    refine ⟨i' + 1, by ring, ?_⟩
    rw [show i' + 1 + 2 = i' + 3 by ring, show 2 ^ (i' + 3) = 8 * 2 ^ i' by ring] at hlo hhi
    by_cases htop : 2 ^ (i' + 1) < 2 * x
    · rcases hxtop htop with rfl | ⟨c, hc1, hc2, rfl⟩
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'
        · simp at hhi
        · exact Or.inl ⟨2, by omega, by omega, by ring⟩
      · rw [show i' + 1 - 1 = i' by omega] at hlo hhi ⊢
        -- 2^c > 2^i' - 4 and c ≤ i' - 1 force i' = 2, c = 1
        have hci : 2 * 2 ^ c ≤ 2 ^ i' := by
          have := pow_ge_of_le (show c + 1 ≤ i' by omega); rw [pow_succ] at this; omega
        have hc : c = 1 := by
          by_contra h
          have : 4 ≤ 2 ^ c := by simpa using pow_ge_of_le (show 2 ≤ c by omega)
          omega
        subst hc
        have hi2 : i' = 2 := by
          by_contra h
          have : 8 ≤ 2 ^ i' := by simpa using pow_ge_of_le (show 3 ≤ i' by omega)
          omega
        subst hi2
        exact Or.inl ⟨1, by omega, by norm_num, by norm_num⟩
    · push Not at htop
      rw [hp] at htop
      have hi2 : i' ≤ 1 := by
        by_contra h
        have : 4 ≤ 2 ^ i' := by simpa using pow_ge_of_le (show 2 ≤ i' by omega)
        omega
      rcases Nat.lt_or_ge i' 1 with h0 | h1
      · have : i' = 0 := by omega
        subst this; simp at htop; omega
      · have : i' = 1 := by omega
        subst this
        have hx : x = 2 := by simp at htop; omega
        subst hx
        exact Or.inl ⟨1, by omega, by omega, by norm_num⟩

/-- Product of two top-band non-powers that stays in the second band. -/
theorem top_top {c d p q : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hhi : 2 * (2 ^ c * (2 ^ p + 1) * (2 ^ d * (2 ^ q + 1))) ≤ 2 ^ (c + p + 1 + (d + q + 1))) :
    Form2 (c + d + p + q) (2 ^ c * (2 ^ p + 1) * (2 ^ d * (2 ^ q + 1))) := by
  have e : 2 ^ c * (2 ^ p + 1) * (2 ^ d * (2 ^ q + 1)) = 2 ^ (c + d) * (2 ^ p + 1) * (2 ^ q + 1) := by
    ring
  rw [e] at hhi ⊢
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact Or.inr (Or.inr (Or.inl ⟨c + d, p, q, by omega, hp, hpq, by ring, rfl⟩))
  · rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · exfalso
      have : p = 1 := by omega
      subst this
      have e2 : 2 ^ (c + 1 + 1 + (d + 1 + 1)) = 16 * 2 ^ (c + d) := by ring
      rw [e2] at hhi
      have : 0 < 2 ^ (c + d) := by positivity
      norm_num at hhi
      omega
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      exact Or.inr (Or.inl ⟨c + d, p' + 3, by omega, by omega, by omega, by ring⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨c + d, q, p, by omega, hq, hqp, by ring, by ring⟩))

/-- Top-band values: either `2^k` or `2^c (2^t + 1)` with `k = c + t + 1`. -/
theorem topForm_cases {k v : ℕ} (h : TopForm k v) :
    v = 2 ^ k ∨ ∃ c t, 1 ≤ c ∧ 1 ≤ t ∧ k = c + t + 1 ∧ v = 2 ^ c * (2 ^ t + 1) := by
  rcases h with rfl | ⟨c, hc1, hc2, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨t, rfl⟩ : ∃ t, k = c + t + 2 := ⟨k - c - 2, by omega⟩
    refine Or.inr ⟨c, t + 1, hc1, by omega, by omega, ?_⟩
    rw [show c + t + 2 - 1 = c + (t + 1) by omega]; ring

theorem band_invariant (e : Expr) : 2 ^ e.ones < 4 * val2 e → Band e.ones (val2 e) := by
  induction e with
  | one => intro _; exact Or.inl (Or.inl rfl)
  | add a b iha ihb =>
    intro h
    by_cases htop : 2 ^ (Expr.add a b).ones < 2 * val2 (Expr.add a b)
    · exact Or.inl (top_band _ htop)
    push Not at htop
    right
    simp only [Expr.ones, val2] at h htop ⊢
    have hx := val2_le_pow a; have hy := val2_le_pow b
    have ha1 := a.one_le_ones; have hb1 := b.one_le_ones
    have hxe := two_dvd_val2 a; have hye := two_dvd_val2 b
    have hx2 := two_le_val2 a; have hy2 := two_le_val2 b
    rcases Nat.lt_or_ge b.ones 3 with hb3 | hb3
    · have hj : b.ones = 1 ∨ b.ones = 2 := by omega
      have hyv : val2 b = 2 * b.ones := by
        rcases hj with h1 | h2
        · rw [val2_of_ones_one h1, h1]
        · rw [val2_of_ones_two h2, h2]
      obtain ⟨m, hm, hf⟩ := sum_small hj hyv hxe hx2 hx (fun ht => top_band a ht) h htop
      exact ⟨m, hm, htop, hf⟩
    rcases Nat.lt_or_ge a.ones 3 with ha3 | ha3
    · have hj : a.ones = 1 ∨ a.ones = 2 := by omega
      have hyv : val2 a = 2 * a.ones := by
        rcases hj with h1 | h2
        · rw [val2_of_ones_one h1, h1]
        · rw [val2_of_ones_two h2, h2]
      obtain ⟨m, hm, hf⟩ := sum_small hj hyv hye hy2 hy (fun ht => top_band b ht)
        (by rw [add_comm b.ones, add_comm (val2 b)]; exact h)
        (by rw [add_comm b.ones, add_comm (val2 b)]; exact htop)
      exact ⟨m, by omega, htop, by rw [add_comm]; exact hf⟩
    · exfalso
      obtain ⟨S, hS⟩ : ∃ S, a.ones + b.ones = S + 2 := ⟨a.ones + b.ones - 2, by omega⟩
      have h1 : 2 ^ a.ones + 2 ^ b.ones ≤ 2 ^ S := by
        rcases le_total a.ones b.ones with hab | hab
        · have := pow_ge_of_le hab
          have := pow_ge_of_le (show b.ones + 1 ≤ S by omega)
          rw [pow_succ] at this; omega
        · have := pow_ge_of_le hab
          have := pow_ge_of_le (show a.ones + 1 ≤ S by omega)
          rw [pow_succ] at this; omega
      have h2 : 2 ^ (a.ones + b.ones) = 4 * 2 ^ S := by rw [hS, pow_add]; ring
      omega
  | mul a b iha ihb =>
    intro h
    by_cases htop : 2 ^ (Expr.mul a b).ones < 2 * val2 (Expr.mul a b)
    · exact Or.inl (top_band _ htop)
    push Not at htop
    right
    simp only [Expr.ones, val2] at h htop ⊢
    have hx := val2_le_pow a; have hy := val2_le_pow b
    have ha1 := a.one_le_ones; have hb1 := b.one_le_ones
    have hx2 := two_le_val2 a; have hy2 := two_le_val2 b
    rw [pow_add] at h htop
    have hxa : 2 ^ a.ones < 4 * val2 a := by
      by_contra hc; push Not at hc; nlinarith
    have hyb : 2 ^ b.ones < 4 * val2 b := by
      by_contra hc; push Not at hc; nlinarith
    rcases iha hxa with hxT | ⟨mx, hmx, hx2b, hfx⟩ <;> rcases ihb hyb with hyT | ⟨my, hmy, hy2b, hfy⟩
    · -- top × top
      have hxg := topForm_gt ha1 hxT; have hyg := topForm_gt hb1 hyT
      rcases topForm_cases hxT with hxv | ⟨c, p, hc, hp, hk1, hxv⟩ <;>
        rcases topForm_cases hyT with hyv | ⟨d, q, hd, hq, hk2, hyv⟩
      · exfalso; rw [hxv] at htop; nlinarith
      · exfalso; rw [hxv] at htop; nlinarith
      · exfalso; rw [hyv] at htop; nlinarith
      · refine ⟨c + d + p + q, by omega, by rw [pow_add]; exact htop, ?_⟩
        rw [hxv, hyv]
        apply top_top hc hd hp hq
        rw [← hxv, ← hyv, ← hk1, ← hk2, pow_add]; exact htop
    · -- top × band2
      rcases topForm_cases hxT with hxv | ⟨c, t, hc, ht, hk1, hxv⟩
      · refine ⟨my + a.ones, by omega, by rw [pow_add]; exact htop, ?_⟩
        rw [hxv]; exact form2_shift a.ones hfy
      · refine ⟨c + t + 1 + my, by omega, by rw [pow_add]; exact htop, ?_⟩
        rw [hxv]
        apply hard_product hc ht hfy
        have e1 : 2 ^ a.ones * 2 ^ b.ones = 2 ^ c * 4 * 2 ^ (t + my + 1) := by
          rw [hk1, hmy]; ring
        rw [hxv, e1] at h
        have : 0 < 2 ^ c * 4 := by positivity
        have h' : 2 ^ c * 4 * 2 ^ (t + my + 1) < 2 ^ c * 4 * ((2 ^ t + 1) * val2 b) := by
          calc 2 ^ c * 4 * 2 ^ (t + my + 1) < 4 * (2 ^ c * (2 ^ t + 1) * val2 b) := h
            _ = 2 ^ c * 4 * ((2 ^ t + 1) * val2 b) := by ring
        exact Nat.lt_of_mul_lt_mul_left h'
    · -- band2 × top
      rcases topForm_cases hyT with hyv | ⟨d, t, hd, ht, hk2, hyv⟩
      · refine ⟨mx + b.ones, by omega, by rw [pow_add]; exact htop, ?_⟩
        rw [hyv, mul_comm]; exact form2_shift b.ones hfx
      · refine ⟨d + t + 1 + mx, by omega, by rw [pow_add]; exact htop, ?_⟩
        rw [hyv, mul_comm]
        apply hard_product hd ht hfx
        have e1 : 2 ^ a.ones * 2 ^ b.ones = 2 ^ d * 4 * 2 ^ (t + mx + 1) := by
          rw [hk2, hmx]; ring
        rw [hyv, e1] at h
        have h' : 2 ^ d * 4 * 2 ^ (t + mx + 1) < 2 ^ d * 4 * ((2 ^ t + 1) * val2 a) := by
          calc 2 ^ d * 4 * 2 ^ (t + mx + 1) < 4 * (val2 a * (2 ^ d * (2 ^ t + 1))) := h
            _ = 2 ^ d * 4 * ((2 ^ t + 1) * val2 a) := by ring
        exact Nat.lt_of_mul_lt_mul_left h'
    · -- band2 × band2: impossible
      exfalso
      nlinarith

/-- **Zhang's Corollary 4 (weight form), proved.** -/
theorem zhangCor4_holds : ZhangCor4 := by
  intro n hn hpos hw
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, hc⟩ := C2_spec hn (by obtain ⟨t, rfl⟩ := hn; omega)
  have hb : 2 ^ e.ones < 4 * val2 e := by rw [he, hc]; exact hlt
  rcases band_invariant e hb with hT | ⟨m, -, -, hF⟩
  · have := wt_le_two_of_topForm hT; rw [he] at this; omega
  · have := wt_le_four_of_form2 hF; rw [he] at this; omega

end AxiomIC.Two
