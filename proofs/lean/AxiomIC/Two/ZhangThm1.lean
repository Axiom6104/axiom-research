/-
Axiom Research — Zhang's Theorem 1 (INTEGERS 24 (2024) A109), both directions, formally.
Let n ∈ 2ℤ⁺ with 2^m < n ≤ 2^(m+1).
 (1) ‖n‖₂ = m+1  iff  n = 2^(m+1) or n = 2^m + 2^m' for some 1 ≤ m' < m.
 (2) ‖n‖₂ = m+2  iff  n is of one of the forms
     (a) 2^m1 + 2^m2 + 2^m3,  m = m1 > m2 > m3 ≥ 1;
     (b) 2^m1 + 2^m2 + 2^m3 + 2^m4,  m = m1 > m2 > m3 > m4 ≥ 2,  m1 + m4 = m2 + m3;
     (c) 2^m1 + 2^(m1-3) + 2^m2 + 2^(m2-1),  m = m1 ≥ m2 + 3 ≥ 6;
     (d) 2^m + 2^(m-5) + 2^(m-6) + 2^(m-7),  m ≥ 10.
-/
import AxiomIC.Two.Level2Class

namespace AxiomIC.Two

open AxiomIC

/-! ### Upper-bound constructions -/

theorem C2_add_two_le {z : ℕ} (hz : 2 ∣ z) (hz2 : 2 ≤ z) : C2 (z + 2) ≤ C2 z + 1 := by
  have := C2_add_le hz hz2 (dvd_refl 2) le_rfl
  have := C2_two_le; omega

theorem C2_pow_add_two_le {a : ℕ} (ha : 1 ≤ a) : C2 (2 ^ a + 2) ≤ a + 1 := by
  have h := C2_add_two_le (z := 2 ^ a) (dvd_pow_self 2 (by omega)) (two_le_two_pow ha)
  rw [C2_two_pow ha] at h; exact h

/-- `‖2^a + 2^b‖₂ ≤ a + 1` for `a > b ≥ 1`. -/
theorem C2_two_powers_le {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) : C2 (2 ^ a + 2 ^ b) ≤ a + 1 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, a = b' + 1 + d + 1 := ⟨a - b' - 2, by omega⟩
  have e : 2 ^ (b' + 1 + d + 1) + 2 ^ (b' + 1) = 2 ^ b' * (2 ^ (d + 2) + 2) := by ring
  rw [e]
  have h1 := C2_two_pow_mul_le b' (z := 2 ^ (d + 2) + 2)
    (dvd_add (dvd_pow_self 2 (by omega)) (dvd_refl 2)) (by have := two_le_two_pow (show 1 ≤ d + 2 by omega); omega)
  have h2 := C2_pow_add_two_le (show 1 ≤ d + 2 by omega)
  omega

/-- `‖2^a + 2^b + 2^c‖₂ ≤ a + 2` for `a > b > c ≥ 1`. -/
theorem C2_three_powers_le {a b c : ℕ} (hc : 1 ≤ c) (hbc : c < b) (hab : b < a) :
    C2 (2 ^ a + 2 ^ b + 2 ^ c) ≤ a + 2 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, b = c' + 1 + u + 1 := ⟨b - c' - 2, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, a = c' + 1 + u + 1 + w + 1 := ⟨a - (c' + 1 + u + 1) - 1, by omega⟩
  have e : 2 ^ (c' + 1 + u + 1 + w + 1) + 2 ^ (c' + 1 + u + 1) + 2 ^ (c' + 1) =
      2 ^ c' * ((2 ^ (u + w + 3) + 2 ^ (u + 2)) + 2) := by ring
  rw [e]
  have hW : 2 ∣ 2 ^ (u + w + 3) + 2 ^ (u + 2) :=
    dvd_add (dvd_pow_self 2 (by omega)) (dvd_pow_self 2 (by omega))
  have hW2 : 2 ≤ 2 ^ (u + w + 3) + 2 ^ (u + 2) :=
    le_trans (two_le_two_pow (show 1 ≤ u + 2 by omega)) (Nat.le_add_left _ _)
  have h1 := C2_two_pow_mul_le c' (z := (2 ^ (u + w + 3) + 2 ^ (u + 2)) + 2)
    (dvd_add hW (dvd_refl 2)) (by omega)
  have h2 := C2_add_two_le hW hW2
  have h3 := C2_two_powers_le (a := u + w + 3) (b := u + 2) (by omega) (by omega)
  omega

/-! ### Binary weights of distinct sums of powers -/

theorem wt_one : wt 1 = 1 := by rw [wt_eq_wtF (f := 2) (by norm_num)]; rfl

theorem wt_three_powers {a b c : ℕ} (hbc : c < b) (hab : b < a) : wt (2 ^ a + 2 ^ b + 2 ^ c) = 3 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = c + u + 1 := ⟨b - c - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, a = c + u + 1 + w + 1 := ⟨a - (c + u + 1) - 1, by omega⟩
  have e : 2 ^ (c + u + 1 + w + 1) + 2 ^ (c + u + 1) + 2 ^ c =
      2 ^ c * (2 ^ (u + 1) * (2 ^ (w + 1) * 1 + 1) + 1) := by ring
  rw [e, wt_pow_mul, wt_shift_add (u + 1) _ 1 (Nat.one_lt_two_pow (by omega)),
    wt_shift_add (w + 1) 1 1 (Nat.one_lt_two_pow (by omega)), wt_one]

theorem wt_four_powers {a b c d : ℕ} (hcd : d < c) (hbc : c < b) (hab : b < a) :
    wt (2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) = 4 := by
  obtain ⟨u, rfl⟩ : ∃ u, c = d + u + 1 := ⟨c - d - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = d + u + 1 + v + 1 := ⟨b - (d + u + 1) - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, a = d + u + 1 + v + 1 + w + 1 := ⟨a - (d + u + 1 + v + 1) - 1, by omega⟩
  have e : 2 ^ (d + u + 1 + v + 1 + w + 1) + 2 ^ (d + u + 1 + v + 1) + 2 ^ (d + u + 1) + 2 ^ d =
      2 ^ d * (2 ^ (u + 1) * (2 ^ (v + 1) * (2 ^ (w + 1) * 1 + 1) + 1) + 1) := by ring
  rw [e, wt_pow_mul, wt_shift_add (u + 1) _ 1 (Nat.one_lt_two_pow (by omega)),
    wt_shift_add (v + 1) _ 1 (Nat.one_lt_two_pow (by omega)),
    wt_shift_add (w + 1) 1 1 (Nat.one_lt_two_pow (by omega)), wt_one]

/-- Lower bound `m + 2 ≤ C2 n` for even `n > 2^m` of weight ≥ 3 (Corollary 2). -/
theorem le_C2_of_wt3 {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) (hw : 3 ≤ wt n) : m + 2 ≤ C2 n := by
  have hp : 0 < 2 ^ m := by positivity
  have h := zhangCor2_holds n hn (by omega) hw
  by_contra hc
  push Not at hc
  have : 2 ^ C2 n ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at this
  omega

/-! ### Theorem 1 -/

/-- Zhang's forms (a)–(d) of Theorem 1(2), transcribed literally. -/
def ZhangForms (m n : ℕ) : Prop :=
  (∃ m2 m3, m > m2 ∧ m2 > m3 ∧ m3 ≥ 1 ∧ n = 2 ^ m + 2 ^ m2 + 2 ^ m3) ∨
  (∃ m2 m3 m4, m > m2 ∧ m2 > m3 ∧ m3 > m4 ∧ m4 ≥ 2 ∧ m + m4 = m2 + m3 ∧
      n = 2 ^ m + 2 ^ m2 + 2 ^ m3 + 2 ^ m4) ∨
  (∃ m2, m ≥ m2 + 3 ∧ m2 + 3 ≥ 6 ∧ n = 2 ^ m + 2 ^ (m - 3) + 2 ^ m2 + 2 ^ (m2 - 1)) ∨
  (m ≥ 10 ∧ n = 2 ^ m + 2 ^ (m - 5) + 2 ^ (m - 6) + 2 ^ (m - 7))

theorem lt_C2_of_gt {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) : m + 1 ≤ C2 n := by
  have hp : 0 < 2 ^ m := by positivity
  have h := le_pow_C2 hn (by omega)
  by_contra hc
  push Not at hc
  have : 2 ^ C2 n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Zhang, Theorem 1(1).** -/
theorem zhang_thm1_1 {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) (hhi : n ≤ 2 ^ (m + 1)) :
    C2 n = m + 1 ↔ n = 2 ^ (m + 1) ∨ ∃ m', 1 ≤ m' ∧ m' < m ∧ n = 2 ^ m + 2 ^ m' := by
  have hp : 0 < 2 ^ m := by positivity
  constructor
  · intro hC
    obtain ⟨e, he, hc⟩ := C2_spec hn (by omega)
    have htop : 2 ^ e.ones < 2 * val2 e := by
      rw [he, hc, hC, pow_succ]; omega
    rcases top_band e htop with h1 | ⟨c, hc1, hc2, h2⟩
    · left; rw [← he, h1, hc, hC]
    · right
      rw [hc, hC] at hc2 h2
      exact ⟨c, hc1, by omega, by rw [← he, h2, show m + 1 - 1 = m by omega]⟩
  · rintro (rfl | ⟨m', h1, h2, rfl⟩)
    · exact C2_two_pow (by omega)
    · exact le_antisymm (C2_two_powers_le h1 h2) (lt_C2_of_gt hn hlo)

/-- **Zhang, Theorem 1(2).** -/
theorem zhang_thm1_2 {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) (hhi : n ≤ 2 ^ (m + 1)) :
    C2 n = m + 2 ↔ ZhangForms m n := by
  have hp : 0 < 2 ^ m := by positivity
  constructor
  · intro hC
    obtain ⟨e, he, hc⟩ := C2_spec hn (by omega)
    have hb : 2 ^ e.ones < 4 * val2 e := by
      rw [he, hc, hC, pow_add]; omega
    rcases band_invariant e hb with hT | ⟨m', hm', -, hF⟩
    · exfalso
      have := topForm_gt (by rw [hc, hC]; omega) hT
      rw [he, hc, hC, pow_succ, pow_succ] at this
      rw [pow_succ] at hhi; omega
    · rw [hc, hC] at hm'
      have hmm : m' = m := by omega
      subst hmm
      rw [he] at hF
      rcases hF with ⟨s, h1, h2, hv⟩ | ⟨c, g, h1, h2, h3, hv⟩ | ⟨d, α, β, h1, h2, h3, h4, hv⟩ |
        ⟨e', g, h1, h2, hv⟩ | ⟨h, h1, hv⟩
      · exfalso
        have h1' : C2 n = m' + 1 := by
          rw [zhang_thm1_1 hn hlo hhi]
          rcases Nat.lt_or_ge s m' with hs | hs
          · exact Or.inr ⟨s, h1, hs, hv⟩
          · left; rw [hv, show s = m' by omega, pow_succ]; ring
        omega
      · exact Or.inl ⟨c + g, c, by omega, by omega, h1, by rw [hv]⟩
      · refine Or.inr (Or.inl ⟨d + β, d + α, d, by omega, by omega, by omega, h1, by omega, ?_⟩)
        rw [hv, h4]; ring
      · refine Or.inr (Or.inr (Or.inl ⟨e' + 1, by omega, by omega, ?_⟩))
        rw [hv, show m' - 3 = e' + 1 + g by omega, show e' + 1 - 1 = e' by omega]
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
        rw [hv, h1, show h + 10 - 5 = h + 5 by omega, show h + 10 - 6 = h + 4 by omega,
          show h + 10 - 7 = h + 3 by omega]; ring
  · intro hZ
    apply le_antisymm
    · rcases hZ with ⟨m2, m3, h1, h2, h3, rfl⟩ | ⟨m2, m3, m4, h1, h2, h3, h4, h5, rfl⟩ |
        ⟨m2, h1, h2, rfl⟩ | ⟨h1, rfl⟩
      · exact C2_three_powers_le h3 h2 h1
      · -- 2^(m4-2) (2^(m2-m4+1) + 2) (2^(m3-m4+1) + 2)
        obtain ⟨a, rfl⟩ : ∃ a, m4 = a + 2 := ⟨m4 - 2, by omega⟩
        obtain ⟨u, rfl⟩ : ∃ u, m3 = a + 2 + u + 1 := ⟨m3 - (a + 2) - 1, by omega⟩
        obtain ⟨v, rfl⟩ : ∃ v, m2 = a + 2 + u + 1 + v + 1 := ⟨m2 - (a + 2 + u + 1) - 1, by omega⟩
        have hm : m = a + 2 + u + 1 + v + 1 + u + 1 := by omega
        subst hm
        have e : 2 ^ (a + 2 + u + 1 + v + 1 + u + 1) + 2 ^ (a + 2 + u + 1 + v + 1) +
            2 ^ (a + 2 + u + 1) + 2 ^ (a + 2) =
            2 ^ a * ((2 ^ (u + v + 3) + 2) * (2 ^ (u + 2) + 2)) := by ring
        rw [e]
        have hX : 2 ∣ 2 ^ (u + v + 3) + 2 := dvd_add (dvd_pow_self 2 (by omega)) (dvd_refl 2)
        have hY : 2 ∣ 2 ^ (u + 2) + 2 := dvd_add (dvd_pow_self 2 (by omega)) (dvd_refl 2)
        have hX2 : 2 ≤ 2 ^ (u + v + 3) + 2 := Nat.le_add_left 2 _
        have hY2 : 2 ≤ 2 ^ (u + 2) + 2 := Nat.le_add_left 2 _
        have h1 := C2_two_pow_mul_le a (z := (2 ^ (u + v + 3) + 2) * (2 ^ (u + 2) + 2))
          (Dvd.dvd.mul_right hX _) (le_trans hX2 (Nat.le_mul_of_pos_right _ (by omega)))
        have h2 := C2_mul_le hX hX2 hY hY2
        have h3 := C2_pow_add_two_le (show 1 ≤ u + v + 3 by omega)
        have h4 := C2_pow_add_two_le (show 1 ≤ u + 2 by omega)
        omega
      · -- 2^(m2-3) · 6 · (6·2^j + 2), j = m - m2 - 2
        obtain ⟨a, rfl⟩ : ∃ a, m2 = a + 3 := ⟨m2 - 3, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, m = a + 3 + j + 3 := ⟨m - (a + 3) - 3, by omega⟩
        have e : 2 ^ (a + 3 + j + 3) + 2 ^ (a + 3 + j + 3 - 3) + 2 ^ (a + 3) + 2 ^ (a + 3 - 1) =
            2 ^ a * (6 * (6 * 2 ^ (j + 1) + 2)) := by
          rw [show a + 3 + j + 3 - 3 = a + 3 + j by omega, show a + 3 - 1 = a + 2 by omega]; ring
        rw [e]
        have hW : 2 ∣ 6 * 2 ^ (j + 1) + 2 := by
          exact dvd_add (Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _) (dvd_refl 2)
        have hW2 : 2 ≤ 6 * 2 ^ (j + 1) + 2 := by omega
        have h1 := C2_two_pow_mul_le a (z := 6 * (6 * 2 ^ (j + 1) + 2))
          (Dvd.dvd.mul_right (by norm_num) _) (by omega)
        have h2 := C2_mul_le (x := 6) (by norm_num) (by norm_num) hW hW2
        have h3 := C2_add_two_le (z := 6 * 2 ^ (j + 1)) (Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _)
          (by have := two_le_two_pow (show 1 ≤ j + 1 by omega); omega)
        have h4 := C2_mul_le (x := 6) (y := 2 ^ (j + 1)) (by norm_num) (by norm_num)
          (dvd_pow_self 2 (by omega)) (two_le_two_pow (by omega))
        have h5 := C2_two_pow (show 1 ≤ j + 1 by omega)
        have h6 := C2_six_le
        omega
      · -- 2^(m-10) · (10 · 6 · 18)
        obtain ⟨a, rfl⟩ : ∃ a, m = a + 10 := ⟨m - 10, by omega⟩
        have e : 2 ^ (a + 10) + 2 ^ (a + 10 - 5) + 2 ^ (a + 10 - 6) + 2 ^ (a + 10 - 7) =
            2 ^ a * (10 * (6 * 18)) := by
          rw [show a + 10 - 5 = a + 5 by omega, show a + 10 - 6 = a + 4 by omega,
            show a + 10 - 7 = a + 3 by omega]; ring
        rw [e]
        have h1 := C2_two_pow_mul_le a (z := 10 * (6 * 18)) (by norm_num) (by norm_num)
        have h2 := C2_mul_le (x := 10) (y := 6 * 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h3 := C2_mul_le (x := 6) (y := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have h4 : C2 18 ≤ 5 := by simpa using C2_pow_add_two_le (show 1 ≤ 4 by norm_num)
        have h5 := C2_six_le
        have h6 := C2_ten_le
        omega
    · -- lower bound: weight ≥ 3, then Corollary 2
      apply le_C2_of_wt3 hn hlo
      rcases hZ with ⟨m2, m3, h1, h2, h3, rfl⟩ | ⟨m2, m3, m4, h1, h2, h3, h4, h5, rfl⟩ |
        ⟨m2, h1, h2, rfl⟩ | ⟨h1, rfl⟩
      · rw [wt_three_powers h2 h1]
      · rw [wt_four_powers h3 h2 h1]; omega
      · rcases Nat.lt_or_ge (m2 + 3) m with hlt | hge
        · rw [wt_four_powers (by omega) (by omega) (by omega)]; omega
        · have hm : m = m2 + 3 := by omega
          subst hm
          obtain ⟨b, rfl⟩ : ∃ b, m2 = b + 1 := ⟨m2 - 1, by omega⟩
          rw [show b + 1 + 3 - 3 = b + 1 by omega, show b + 1 - 1 = b by omega]
          have e : 2 ^ (b + 1 + 3) + 2 ^ (b + 1) + 2 ^ (b + 1) + 2 ^ b =
              2 ^ (b + 4) + 2 ^ (b + 2) + 2 ^ b := by ring
          rw [e, wt_three_powers (by omega) (by omega)]
      · rw [wt_four_powers (by omega) (by omega) (by omega)]; omega

end AxiomIC.Two
