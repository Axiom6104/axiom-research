/-
Axiom Research — tools for unconditional lower bounds (used to remove the dependence of
AX-IC-0004 on Zhang's Corollary 4).  Only (F1) and Zhang's Corollary 2 (proved in
`AxiomIC.Two.ZhangCor2`) are used.
-/
import AxiomIC.Two.ZhangCor2

namespace AxiomIC.Two

/-- Lower bound from Zhang's Corollary 2 (now a theorem): if `wt z ≥ 3` and `2^k < 2z`
then `k + 1 ≤ C2 z`. -/
theorem C2_ge_cor2 {z k : ℕ} (hz : 2 ∣ z) (hz2 : 2 ≤ z) (hw : 3 ≤ wt z) (h : 2 ^ k < 2 * z) :
    k + 1 ≤ C2 z := by
  have h1 := zhangCor2_holds z hz (by omega) hw
  by_contra hc
  push Not at hc
  have h2 : 2 ^ C2 z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- In a sum split `x + y = N` (`y ≤ x`) of an expression with fewer than `B` twos,
`y * N ≤ 2^B`. -/
theorem sum_yN {x y N B : ℕ} (hxe : 2 ∣ x) (hye : 2 ∣ y) (hx2 : 2 ≤ x) (hy2 : 2 ≤ y)
    (hyx : y ≤ x) (hs : x + y = N) (hc : C2 x + C2 y = C2 N) (h : C2 N < B) :
    y * N ≤ 2 ^ B := by
  have h1 := le_pow_C2 hxe hx2
  have h2 := le_pow_C2 hye hy2
  have h3 : 2 ^ (C2 N + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ, ← hc, pow_add] at h3
  have h4 : x * y ≤ 2 ^ C2 x * 2 ^ C2 y := Nat.mul_le_mul h1 h2
  have h5 : y * (x + y) ≤ 2 * (x * y) := by nlinarith
  rw [hs] at h5
  nlinarith

/-- An even number `≡ 2 (mod 4)` has no product split into two even factors. -/
theorem no_even_product {x a b : ℕ} (hx : x % 4 = 2) (ha : 2 ∣ a) (hb : 2 ∣ b) (h : a * b = x) :
    False := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have : x = 4 * (a' * b') := by rw [← h]; ring
  omega

/-- The `Lb = 2`, `y = 2`, `s ≥ 2` case of the sum analysis, closed using only (F1) and
Corollary 2: `x = 2^s q - 2` is `≡ 2 (mod 4)`, so its optimal split is a sum `a + b`
with `b ∈ {2,4,6}`, and each case contradicts (F1) or Corollary 2. -/
theorem close2_s2 {q K s x : ℕ} (hs : 2 ≤ s) (hq1 : 2 ^ K < q) (hgap : 8 + 4 * 2 ^ K < 4 * q)
    (hqodd : q % 2 = 1) (hwq : 3 ≤ wt (q - 1))
    (hxq : x + 2 = 2 ^ s * q) (hc : C2 x ≤ s + K + 2) : False := by
  have hP : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hP4 : 4 ∣ 2 ^ s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    exact ⟨2 ^ t, by ring⟩
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hq3 : 2 ^ K + 3 ≤ q := by omega
  have hx4 : x % 4 = 2 := by
    obtain ⟨u, hu⟩ := hP4
    have : x + 2 = 4 * (u * q) := by rw [hxq, hu]; ring
    omega
  have hxe : 2 ∣ x := by omega
  -- x ≥ 2^(s+K) + 10
  have hbig : 2 ^ (s + K) + 10 ≤ x := by
    have h1 : 2 ^ s * (2 ^ K + 3) ≤ 2 ^ s * q := Nat.mul_le_mul_left _ hq3
    have h2 : 2 ^ s * (2 ^ K + 3) = 2 ^ (s + K) + 3 * 2 ^ s := by rw [pow_add]; ring
    linarith
  have hx8 : 8 ≤ x := by have : 0 < 2 ^ (s + K) := (by positivity); omega
  obtain ⟨a, b, hae, hbe, ha2, hb2, hsplit, hcost⟩ := decompose hxe (by omega)
  rcases hsplit with hadd | hmul
  swap
  · exact no_even_product hx4 hae hbe hmul
  -- the sum case; wlog b ≤ a
  have key : ∀ a b : ℕ, 2 ∣ a → 2 ∣ b → 2 ≤ a → 2 ≤ b → b ≤ a → a + b = x →
      C2 a + C2 b = C2 x → False := by
    intro a b hae hbe ha2 hb2 hba hab hcab
    have hlow : 2 ^ (s + K) < x := by omega
    have hyN := sum_yN hae hbe ha2 hb2 hba hab hcab (B := s + K + 3) (by omega)
    -- b * x ≤ 2^(s+K+3) and x > 2^(s+K) give b < 8
    have hb8 : b < 8 := by
      have : b * 2 ^ (s + K) < b * x := Nat.mul_lt_mul_of_pos_left hlow (by omega)
      rw [show s + K + 3 = (s + K) + 3 by ring, pow_add] at hyN
      by_contra hcon
      push Not at hcon
      have : 8 * 2 ^ (s + K) ≤ b * 2 ^ (s + K) := Nat.mul_le_mul_right _ hcon
      norm_num at hyN
      omega
    -- a > 2^(s+K)
    have halow : 2 ^ (s + K) < a := by omega
    have ha_le : a ≤ 2 ^ C2 a := le_pow_C2 hae ha2
    have hcb : 1 ≤ C2 b := by
      have := C2_ge_of_lt (k := 0) hbe hb2 (by norm_num; omega); omega
    rcases (show b = 2 ∨ b = 4 ∨ b = 6 by omega) with rfl | rfl | rfl
    · -- b = 2: C2 a ≤ s+K+1, but wt a ≥ 3 (a = 2^s q - 4), contradicting Corollary 2
      have hwa : 3 ≤ wt a :=
        le_trans hwq (wt_lower (q := q) (j := 2) (by omega) hs (by norm_num; omega))
      have := C2_ge_cor2 (k := s + K + 1) hae ha2 hwa (by rw [pow_succ]; omega)
      omega
    · -- b = 4: C2 a ≤ s+K, contradicting (F1)
      have h4 : 2 ≤ C2 4 := C2_ge_of_lt (k := 1) (by norm_num) (by norm_num) (by norm_num)
      have : 2 ^ C2 a ≤ 2 ^ (s + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · -- b = 6: C2 a ≤ s+K-1, contradicting (F1)
      have h6 : 3 ≤ C2 6 := C2_ge_of_lt (k := 2) (by norm_num) (by norm_num) (by norm_num)
      have : 2 ^ C2 a ≤ 2 ^ (s + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rcases le_total b a with hba | hab
  · exact key a b hae hbe ha2 hb2 hba hadd hcost
  · exact key b a hbe hae hb2 ha2 hab (by omega) (by omega)

end AxiomIC.Two
