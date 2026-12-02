/-
Axiom Research — AX-IC-0011 for levels 1 and 2: numbers of level ≤ L that are not powers of
2 stay below the next power of 2 by a factor 1 − 2^(−2^L):
  level ≤ 1:  4 n ≤ 3 · 2^(m+1),      level ≤ 2:  16 n ≤ 15 · 2^(m+1)
for even n with 2^m < n < 2^(m+1).  Both are sharp (n = 6·2^j, resp. 60·2^j).
Proved from Zhang's Theorem 1 (formalized in ZhangThm1.lean).
-/
import AxiomIC.Two.ZhangThm1

namespace AxiomIC.Two

open AxiomIC

theorem mantissa_level1 {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) (hhi : n < 2 ^ (m + 1))
    (hC : C2 n ≤ m + 1) : 4 * n ≤ 3 * 2 ^ (m + 1) := by
  have hge := lt_C2_of_gt hn hlo
  have hC' : C2 n = m + 1 := by omega
  rcases (zhang_thm1_1 hn hlo hhi.le).mp hC' with h | ⟨m', -, hm', rfl⟩
  · omega
  · have : 2 ^ m' ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    rw [pow_succ]
    omega

theorem mantissa_level2 {n m : ℕ} (hn : 2 ∣ n) (hlo : 2 ^ m < n) (hhi : n < 2 ^ (m + 1))
    (hC : C2 n ≤ m + 2) : 16 * n ≤ 15 * 2 ^ (m + 1) := by
  rcases Nat.lt_or_ge (C2 n) (m + 2) with h1 | h2
  · have := mantissa_level1 hn hlo hhi (by omega)
    omega
  have hC' : C2 n = m + 2 := by omega
  have hP : 0 < 2 ^ m := by positivity
  rcases (zhang_thm1_2 hn hlo hhi.le).mp hC' with ⟨m2, m3, h1, h2, h3, rfl⟩ |
      ⟨m2, m3, m4, h1, h2, h3, h4, h5, rfl⟩ | ⟨m2, h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · -- (a) 2^m + 2^m2 + 2^m3 ≤ (1 + 1/2 + 1/4) 2^m
    obtain ⟨u, rfl⟩ : ∃ u, m = m2 + 1 + u := ⟨m - m2 - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, m2 = m3 + 1 + v := ⟨m2 - m3 - 1, by omega⟩
    have e1 : 2 ^ (m3 + 1 + v + 1 + u) = 2 ^ (m3 + 1 + v) * 2 * 2 ^ u := by
      rw [pow_add, pow_succ]
    have e2 : 2 ^ (m3 + 1 + v) = 2 ^ m3 * 2 * 2 ^ v := by rw [pow_add, pow_succ]
    have hu : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have hv : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have hm3 : 0 < 2 ^ m3 := by positivity
    rw [pow_succ, e1, e2]
    nlinarith [Nat.mul_le_mul_left (2 ^ m3 * 2 ^ v) hu, Nat.mul_le_mul_left (2 ^ m3) hv]
  · -- (b) = 2^m4 (2^a + 1)(2^b + 1) with a = m2 - m4 ≥ 2, b = m3 - m4 ≥ 1
    obtain ⟨b, rfl⟩ : ∃ b, m3 = m4 + 1 + b := ⟨m3 - m4 - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a, m2 = m4 + 1 + b + 1 + a := ⟨m2 - (m4 + 1 + b) - 1, by omega⟩
    have hm : m = m4 + (b + 2 + a) + (b + 1) := by omega
    subst hm
    set X := 2 ^ (b + 2 + a) with hX
    set Y := 2 ^ (b + 1) with hY
    have hX4 : 4 ≤ X := by
      rw [hX]; calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b + 2 + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hY2 : 2 ≤ Y := by rw [hY]; exact two_le_two_pow (by omega)
    have hZ : 0 < 2 ^ m4 := by positivity
    have e : 2 ^ (m4 + (b + 2 + a) + (b + 1)) + 2 ^ (m4 + 1 + b + 1 + a) + 2 ^ (m4 + 1 + b) + 2 ^ m4
        = 2 ^ m4 * ((X + 1) * (Y + 1)) := by
      rw [hX, hY]; ring_nf
    have e' : 2 ^ (m4 + (b + 2 + a) + (b + 1) + 1) = 2 * 2 ^ m4 * (X * Y) := by
      rw [hX, hY]; ring_nf
    rw [e, e']
    have key : 8 * ((X + 1) * (Y + 1)) ≤ 15 * (X * Y) := by nlinarith
    nlinarith [Nat.mul_le_mul_left (2 ^ m4) key]
  · -- (c) 2^m + 2^(m-3) + 2^m2 + 2^(m2-1), m ≥ m2 + 3: at most (1 + 1/8 + 1/8 + 1/16) 2^m
    obtain ⟨c, rfl⟩ : ∃ c, m2 = c + 1 := ⟨m2 - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, m = c + 1 + 3 + u := ⟨m - c - 4, by omega⟩
    rw [show c + 1 + 3 + u - 3 = c + 1 + u by omega, show c + 1 - 1 = c by omega]
    have hu : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    have hc : 0 < 2 ^ c := by positivity
    have e1 : 2 ^ (c + 1 + 3 + u) = 16 * 2 ^ c * 2 ^ u := by rw [pow_add, pow_add]; ring
    have e2 : 2 ^ (c + 1 + u) = 2 * 2 ^ c * 2 ^ u := by rw [pow_add, pow_succ]; ring
    have e3 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
    have e4 : 2 ^ (c + 1 + 3 + u + 1) = 32 * 2 ^ c * 2 ^ u := by rw [pow_succ, e1]; ring
    rw [e4, e1, e2, e3]
    nlinarith [Nat.mul_le_mul_left (2 ^ c) hu]
  · -- (d) 2^m + 2^(m-5) + 2^(m-6) + 2^(m-7) = 135 · 2^(m-7)
    obtain ⟨h, rfl⟩ : ∃ h, m = h + 10 := ⟨m - 10, by omega⟩
    rw [show h + 10 - 5 = h + 5 by omega, show h + 10 - 6 = h + 4 by omega,
      show h + 10 - 7 = h + 3 by omega]
    have e : ∀ j, 2 ^ (h + j) = 2 ^ h * 2 ^ j := fun j => pow_add 2 h j
    rw [show h + 10 + 1 = h + 11 by omega, e 11, e 10, e 5, e 4, e 3]
    have : 0 < 2 ^ h := by positivity
    norm_num
    omega

end AxiomIC.Two
