/-
Axiom Research — tools for the EXTENSION of AX-IC-0004 (AX-IC-0006 partial):
L₃(r) for r ≤ 12 and L₅(r) for r ≤ 7, conditional on Zhang's Corollary 4
(`ZhangCor4`, an explicit hypothesis; Corollary 2 is proved).
-/
import AxiomIC.Two.LowerBoundTools

namespace AxiomIC.Two

/-- General bit-disjointness bound: if `x + d = 2^s q`, `1 ≤ d ≤ 2^s`, `q ≥ 1`, then
`wt (q - 1) ≤ wt x` (indeed `x = 2^s (q-1) + (2^s - d)` with `2^s - d < 2^s`). -/
theorem wt_lower_gen {q d s x : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ s)
    (hx : x + d = 2 ^ s * q) : wt (q - 1) ≤ wt x := by
  obtain ⟨A, rfl⟩ : ∃ A, q = A + 1 := ⟨q - 1, by omega⟩
  have hxe : x = 2 ^ s * A + (2 ^ s - d) := by
    have : 2 ^ s * (A + 1) = 2 ^ s * A + 2 ^ s := by ring
    omega
  rw [hxe, wt_shift_add s A (2 ^ s - d) (by omega)]
  simp

/-- Lower bound from Zhang's Corollary 4 (hypothesis): if `wt z ≥ 5` and `2^k < 4z`
then `k + 1 ≤ C2 z`. -/
theorem C2_ge_cor4 (h4 : ZhangCor4) {z k : ℕ} (hz : 2 ∣ z) (hz2 : 2 ≤ z) (hw : 5 ≤ wt z)
    (h : 2 ^ k < 4 * z) : k + 1 ≤ C2 z := by
  have h1 := h4 z hz (by omega) hw
  by_contra hc
  push Not at hc
  have h2 : 2 ^ C2 z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The `Λ = 3`, `y = 2`, `s ≥ 2` case: `x = 2^s q - 2` with `C2 x ≤ s + K + 3` is
impossible.  `x ≡ 2 (mod 4)` forces a sum split `a + b`, `b < 16`; then Corollary 4
(b = 2), Corollary 2 (b = 4) or (F1) (b ≥ 6) gives a contradiction. -/
theorem close3_s2 (h4 : ZhangCor4) {q K s x : ℕ} (hs : 2 ≤ s) (hq3 : 2 ^ K + 5 ≤ q)
    (hwq : 5 ≤ wt (q - 1)) (hw6 : 3 ≤ wt (4 * q - 6))
    (hxq : x + 2 = 2 ^ s * q) (hc : C2 x ≤ s + K + 3) : False := by
  have hP : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hK0 : 0 < 2 ^ K := by positivity
  have hq1 : 1 ≤ q := by omega
  have hP4 : 4 ∣ 2 ^ s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    exact ⟨2 ^ t, by ring⟩
  have hx4 : x % 4 = 2 := by
    obtain ⟨u, hu⟩ := hP4
    have : x + 2 = 4 * (u * q) := by rw [hxq, hu]; ring
    omega
  have hxe : 2 ∣ x := by omega
  have hbig : 2 ^ (s + K) + 18 ≤ x := by
    have h1 : 2 ^ s * (2 ^ K + 5) ≤ 2 ^ s * q := Nat.mul_le_mul_left _ hq3
    have h2 : 2 ^ s * (2 ^ K + 5) = 2 ^ (s + K) + 5 * 2 ^ s := by rw [pow_add]; ring
    linarith
  have hpos : 0 < 2 ^ (s + K) := by positivity
  obtain ⟨a, b, hae, hbe, ha2, hb2, hsplit, hcost⟩ := decompose hxe (by omega)
  rcases hsplit with hadd | hmul
  swap
  · exact no_even_product hx4 hae hbe hmul
  have key : ∀ a b : ℕ, 2 ∣ a → 2 ∣ b → 2 ≤ a → 2 ≤ b → b ≤ a → a + b = x →
      C2 a + C2 b = C2 x → False := by
    intro a b hae hbe ha2 hb2 hba hab hcab
    have hyN := sum_yN hae hbe ha2 hb2 hba hab hcab (B := s + K + 4) (by omega)
    have hb16 : b < 16 := by
      rw [show s + K + 4 = (s + K) + 4 by ring, pow_add] at hyN
      by_contra hcon
      push Not at hcon
      have h1 : 16 * 2 ^ (s + K) ≤ b * 2 ^ (s + K) := Nat.mul_le_mul_right _ hcon
      have h2 : b * 2 ^ (s + K) < b * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      norm_num at hyN
      omega
    have halow : 2 ^ (s + K) < a := by omega
    have ha_le : a ≤ 2 ^ C2 a := le_pow_C2 hae ha2
    have haq : a + (2 + b) = 2 ^ s * q := by omega
    rcases (show b = 2 ∨ b = 4 ∨ 6 ≤ b by omega) with rfl | rfl | hb6
    · -- b = 2: Corollary 4 on a = 2^s q - 4
      have hwa : 5 ≤ wt a := le_trans hwq (wt_lower_gen (q := q) (d := 4) (by omega) (by norm_num)
        (by omega) (by simpa using haq))
      have h2c : 1 ≤ C2 2 := C2_ge_of_lt (k := 0) (by norm_num) le_rfl (by norm_num)
      have e4 : 2 ^ (s + K + 2) = 4 * 2 ^ (s + K) := by rw [pow_add]; ring
      have := C2_ge_cor4 h4 (k := s + K + 2) hae ha2 hwa (by rw [e4]; omega)
      omega
    · -- b = 4: Corollary 2 on a = 2^s q - 6
      have hwa : 3 ≤ wt a := by
        rcases Nat.lt_or_ge s 3 with hs3 | hs3
        · have hs2 : s = 2 := by omega
          subst hs2
          have : a = 4 * q - 6 := by norm_num at haq; omega
          rw [this]; exact hw6
        · have h8 : 8 ≤ 2 ^ s := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs3
          have hl := wt_lower_gen (q := q) (d := 6) (x := a) (s := s) (by omega) (by norm_num)
            (by omega) (by simpa using haq)
          omega
      have h4c : 2 ≤ C2 4 := C2_ge_of_lt (k := 1) (by norm_num) (by norm_num) (by norm_num)
      have := C2_ge_cor2 (k := s + K + 1) hae ha2 hwa (by rw [pow_succ]; omega)
      omega
    · -- b ≥ 6: C2 b ≥ 3, so C2 a ≤ s + K, contradicting (F1)
      have hcb : 2 + 1 ≤ C2 b := C2_ge_of_lt (k := 2) hbe hb2 (by norm_num; omega)
      have : 2 ^ C2 a ≤ 2 ^ (s + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rcases le_total b a with hba | hab
  · exact key a b hae hbe ha2 hb2 hba hadd hcost
  · exact key b a hbe hae hb2 ha2 hab (by omega) (by omega)

end AxiomIC.Two
