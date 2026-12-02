/-
Axiom Research — tools for using Thurber's theorem (Pacific J. Math. 49 (1973) 229–242)
as an EXPLICIT HYPOTHESIS:

  `ThurberThm`:  ν(n) ≥ 9  ⇒  ℓ(n) ≥ λ(n) + 4      (λ(n) = ⌊log₂ n⌋, ℓ = chainLen).

This is Thurber's published theorem, stated literally (addition chains in their element-set
form, see ChainBound.lean).  It is NOT proved here.  From it and the formally verified
`chainLen_le_C2` we derive the 2-complexity form `ThurberT3`: wt n ≥ 9 ⇒ 8n ≤ 2^‖n‖₂.
-/
import Mathlib.Data.Nat.Log
import AxiomIC.Two.ChainBound
import AxiomIC.Two.Level2Class
import AxiomIC.Two.ExtTools

namespace AxiomIC.Two

open AxiomIC

/-- Thurber (1973): if `ν(n) ≥ 9` then `ℓ(n) ≥ λ(n) + 4`.  (Hypothesis; not proved here.) -/
def ThurberThm : Prop := ∀ n : ℕ, 9 ≤ wt n → Nat.log 2 n + 4 ≤ chainLen n

/-- The 2-complexity consequence used in the induction. -/
def ThurberT3 : Prop := ∀ n, 2 ∣ n → 9 ≤ wt n → 8 * n ≤ 2 ^ C2 n

theorem wt_zero' : wt 0 = 0 := wt_zero

theorem thurberT3_of_thm (hT : ThurberThm) : ThurberT3 := by
  intro n hn hw
  have hn0 : n ≠ 0 := by rintro rfl; rw [wt_zero] at hw; omega
  have hn2 : 2 ≤ n := by obtain ⟨t, rfl⟩ := hn; omega
  have h1 := hT n hw
  have h2 := chainLen_le_C2 hn hn2
  have h3 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h4 : 2 ^ (Nat.log 2 n + 4) ≤ 2 ^ C2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (Nat.log 2 n + 4) = 8 * 2 ^ (Nat.log 2 n + 1) := by
    rw [show Nat.log 2 n + 4 = (Nat.log 2 n + 1) + 3 by ring, pow_add]; ring
  omega

/-- If `wt z ≥ 9` and `2^k < 8 z` then `k + 1 ≤ C2 z`. -/
theorem C2_ge_t3 (hT : ThurberT3) {z k : ℕ} (hz : 2 ∣ z) (hw : 9 ≤ wt z)
    (h : 2 ^ k < 8 * z) : k + 1 ≤ C2 z := by
  have h1 := hT z hz hw
  by_contra hc
  push Not at hc
  have h2 : 2 ^ C2 z ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem close3 (hT : ThurberT3) {x s K : ℕ} (hxe : 2 ∣ x)
    (hlow : 2 ^ (s + K) < x) (hw : 9 ≤ wt x) (hc : C2 x ≤ s + K + 3) : False := by
  have h1 := hT x hxe hw
  have h2 : 2 ^ C2 x ≤ 2 ^ (s + K + 3) := Nat.pow_le_pow_right (by norm_num) hc
  rw [pow_succ, pow_succ, pow_succ] at h2
  omega

/-- The `Λ = 4`, `y = 2`, `s ≥ 2` case: `x = 2^s q - 2` with `C2 x ≤ s + K + 4` is
impossible.  `x ≡ 2 (mod 4)` forces a sum split `a + b` with `b < 32`; then (T3) (b = 2),
Corollary 4 (b = 4), Corollary 2 (b = 6, 8) or (F1) (b ≥ 10) gives a contradiction. -/
theorem close4_s2 (hT : ThurberT3) {q K s x : ℕ} (hs : 2 ≤ s) (hq3 : 2 ^ K + 9 ≤ q)
    (hwq : 9 ≤ wt (q - 1)) (hw6 : 5 ≤ wt (4 * q - 6)) (hw8 : 3 ≤ wt (4 * q - 8))
    (hw10 : 3 ≤ wt (4 * q - 10)) (hw10' : 3 ≤ wt (8 * q - 10))
    (hxq : x + 2 = 2 ^ s * q) (hc : C2 x ≤ s + K + 4) : False := by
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
  have hbig : 2 ^ (s + K) + 34 ≤ x := by
    have h1 : 2 ^ s * (2 ^ K + 9) ≤ 2 ^ s * q := Nat.mul_le_mul_left _ hq3
    have h2 : 2 ^ s * (2 ^ K + 9) = 2 ^ (s + K) + 9 * 2 ^ s := by rw [pow_add]; ring
    linarith
  have hpos : 0 < 2 ^ (s + K) := by positivity
  obtain ⟨a, b, hae, hbe, ha2, hb2, hsplit, hcost⟩ := decompose hxe (by omega)
  rcases hsplit with hadd | hmul
  swap
  · exact no_even_product hx4 hae hbe hmul
  have key : ∀ a b : ℕ, 2 ∣ a → 2 ∣ b → 2 ≤ a → 2 ≤ b → b ≤ a → a + b = x →
      C2 a + C2 b = C2 x → False := by
    intro a b hae hbe ha2 hb2 hba hab hcab
    have hyN := sum_yN hae hbe ha2 hb2 hba hab hcab (B := s + K + 5) (by omega)
    have hb32 : b < 32 := by
      rw [show s + K + 5 = (s + K) + 5 by ring, pow_add] at hyN
      by_contra hcon
      push Not at hcon
      have h1 : 32 * 2 ^ (s + K) ≤ b * 2 ^ (s + K) := Nat.mul_le_mul_right _ hcon
      have h2 : b * 2 ^ (s + K) < b * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      norm_num at hyN
      omega
    have halow : 2 ^ (s + K) < a := by omega
    have ha_le : a ≤ 2 ^ C2 a := le_pow_C2 hae ha2
    have haq : a + (2 + b) = 2 ^ s * q := by omega
    have hs3 : s = 2 ∨ 3 ≤ s := by omega
    rcases (show b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ 10 ≤ b by omega) with rfl | rfl | rfl | rfl | hb10
    · -- b = 2: (T3) on a = 2^s q - 4
      have hwa : 9 ≤ wt a := le_trans hwq (wt_lower_gen (q := q) (d := 4) hq1 (by norm_num)
        (by omega) (by simpa using haq))
      have h2c : 1 ≤ C2 2 := C2_ge_of_lt (k := 0) (by norm_num) le_rfl (by norm_num)
      have e8 : 2 ^ (s + K + 3) = 8 * 2 ^ (s + K) := by rw [pow_add]; ring
      have := C2_ge_t3 hT (k := s + K + 3) hae hwa (by rw [e8]; omega)
      omega
    · -- b = 4: Corollary 4 on a = 2^s q - 6
      have hwa : 5 ≤ wt a := by
        rcases hs3 with rfl | hs3
        · have : a = 4 * q - 6 := by norm_num at haq; omega
          rw [this]; exact hw6
        · have h8 : 8 ≤ 2 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs3)
          have := wt_lower_gen (q := q) (d := 6) (x := a) (s := s) hq1 (by norm_num) (by omega)
            (by simpa using haq)
          omega
      have h4c : 2 ≤ C2 4 := C2_ge_of_lt (k := 1) (by norm_num) (by norm_num) (by norm_num)
      have e4 : 2 ^ (s + K + 2) = 4 * 2 ^ (s + K) := by rw [pow_add]; ring
      have := C2_ge_cor4 zhangCor4_holds (k := s + K + 2) hae ha2 hwa (by rw [e4]; omega)
      omega
    · -- b = 6: Corollary 2 on a = 2^s q - 8
      have hwa : 3 ≤ wt a := by
        rcases hs3 with rfl | hs3
        · have : a = 4 * q - 8 := by norm_num at haq; omega
          rw [this]; exact hw8
        · have h8 : 8 ≤ 2 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs3)
          have := wt_lower_gen (q := q) (d := 8) (x := a) (s := s) hq1 (by norm_num) (by omega)
            (by simpa using haq)
          omega
      have h6c : 3 ≤ C2 6 := C2_ge_of_lt (k := 2) (by norm_num) (by norm_num) (by norm_num)
      have := C2_ge_cor2 (k := s + K + 1) hae ha2 hwa (by rw [pow_succ]; omega)
      omega
    · -- b = 8: Corollary 2 on a = 2^s q - 10
      have hwa : 3 ≤ wt a := by
        rcases (show s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | hs4
        · have : a = 4 * q - 10 := by norm_num at haq; omega
          rw [this]; exact hw10
        · have : a = 8 * q - 10 := by norm_num at haq; omega
          rw [this]; exact hw10'
        · have h16 : 16 ≤ 2 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs4)
          have := wt_lower_gen (q := q) (d := 10) (x := a) (s := s) hq1 (by norm_num) (by omega)
            (by simpa using haq)
          omega
      have h8c : 3 ≤ C2 8 := C2_ge_of_lt (k := 2) (by norm_num) (by norm_num) (by norm_num)
      have := C2_ge_cor2 (k := s + K + 1) hae ha2 hwa (by rw [pow_succ]; omega)
      omega
    · -- b ≥ 10: C2 b ≥ 4, so C2 a ≤ s + K, contradicting (F1)
      have hcb : 3 + 1 ≤ C2 b := C2_ge_of_lt (k := 3) hbe hb2 (by norm_num; omega)
      have : 2 ^ C2 a ≤ 2 ^ (s + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rcases le_total b a with hba | hab
  · exact key a b hae hbe ha2 hb2 hba hadd hcost
  · exact key b a hbe hae hb2 ha2 hab (by omega) (by omega)

end AxiomIC.Two
