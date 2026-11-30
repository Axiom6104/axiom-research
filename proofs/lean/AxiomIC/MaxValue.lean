/-
Axiom Research — PO-1: the largest number of complexity ≤ k, and the
Selfridge lower bound  n^3 ≤ 3^(C n)  (i.e. C(n) ≥ 3 log₃ n).

Classical result (Mahler–Popken 1953 / Selfridge; see Guy 1986).  This file is
a formalization, not new mathematics.  Informal proof:
proofs/informal/PO-1_max_value_selfridge.md
-/
import AxiomIC.Basic

namespace AxiomIC

open Expr

/-- `E k`: the largest value of an expression with `k` ones (`k ≥ 1`).
`E 0 = 1` is a junk value. -/
def E : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | k + 5 => 3 * E (k + 2)

theorem E_add_three {k : ℕ} (hk : 2 ≤ k) : E (k + 3) = 3 * E k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rfl

/-- Closed forms (agree with OEIS A000792 for k ≥ 1). -/
theorem E_closed (m : ℕ) :
    E (3 * m + 3) = 3 ^ (m + 1) ∧ E (3 * m + 4) = 4 * 3 ^ m ∧ E (3 * m + 2) = 2 * 3 ^ m := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (m + 1) + 3 = (3 * m + 3) + 3 by ring, E_add_three (by omega), h1]; ring
    · rw [show 3 * (m + 1) + 4 = (3 * m + 4) + 3 by ring, E_add_three (by omega), h2]; ring
    · rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by ring, E_add_three (by omega), h3]; ring

/-- Lemma B: `E` is strictly increasing on `k ≥ 1`. -/
theorem E_lt_succ : ∀ k, 1 ≤ k → E k < E (k + 1)
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | k + 5, _ => by
    have ih : E (k + 2) < E (k + 3) := E_lt_succ (k + 2) (by omega)
    rw [show k + 5 = (k + 2) + 3 by omega, E_add_three (by omega),
      show k + 2 + 3 + 1 = (k + 3) + 3 by omega, E_add_three (by omega)]
    omega

theorem E_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : E i ≤ E j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ih.trans (E_lt_succ j (by omega)).le

theorem one_le_E : ∀ k, 1 ≤ E k
  | 0 => by decide
  | k + 1 => (E_mono (le_refl 1) (by omega : 1 ≤ k + 1))

/-- Lemma C: `E i * E j ≤ E (i + j)` for `i, j ≥ 1`. -/
theorem E_mul_le_aux : ∀ n i j, i + j ≤ n → 1 ≤ i → 1 ≤ j → E i * E j ≤ E (i + j) := by
  intro n
  induction n with
  | zero => intro i j h hi hj; omega
  | succ n ih =>
    intro i j hn hi hj
    by_cases h5i : 5 ≤ i
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 3 := ⟨i - 3, by omega⟩
      have h := ih a j (by omega) (by omega) hj
      rw [E_add_three (by omega), show a + 3 + j = (a + j) + 3 by omega,
        E_add_three (by omega)]
      calc 3 * E a * E j = 3 * (E a * E j) := by ring
        _ ≤ 3 * E (a + j) := Nat.mul_le_mul_left 3 h
    · by_cases h5j : 5 ≤ j
      · obtain ⟨b, rfl⟩ : ∃ b, j = b + 3 := ⟨j - 3, by omega⟩
        have h := ih i b (by omega) hi (by omega)
        rw [E_add_three (by omega), show i + (b + 3) = (i + b) + 3 by omega,
          E_add_three (by omega)]
        calc E i * (3 * E b) = 3 * (E i * E b) := by ring
          _ ≤ 3 * E (i + b) := Nat.mul_le_mul_left 3 h
      · interval_cases i <;> interval_cases j <;> decide

theorem E_mul_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : E i * E j ≤ E (i + j) :=
  E_mul_le_aux (i + j) i j le_rfl hi hj

/-- Lemma D: `E i + E j ≤ E (i + j)` for `i, j ≥ 1`. -/
theorem E_add_le {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : E i + E j ≤ E (i + j) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hi2
  · have := E_lt_succ j hj
    rw [show (1 : ℕ) + j = j + 1 by omega]
    simp only [show E 1 = 1 from rfl]; omega
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · have := E_lt_succ i hi
    simp only [show E 1 = 1 from rfl]; omega
  have hEi : 2 ≤ E i := (show E 2 = 2 from rfl) ▸ E_mono (by norm_num) hi2
  have hEj : 2 ≤ E j := (show E 2 = 2 from rfl) ▸ E_mono (by norm_num) hj2
  have hm := E_mul_le hi hj
  nlinarith

/-- Lemma E: `E k ^ 3 ≤ 3 ^ k` for `k ≥ 1`. -/
theorem E_cube_le : ∀ k, 1 ≤ k → E k ^ 3 ≤ 3 ^ k
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := E_cube_le (k + 2) (by omega)
    rw [show k + 5 = (k + 2) + 3 by omega, E_add_three (by omega), pow_add]
    calc (3 * E (k + 2)) ^ 3 = 27 * E (k + 2) ^ 3 := by ring
      _ ≤ 27 * 3 ^ (k + 2) := Nat.mul_le_mul_left 27 ih
      _ = 3 ^ (k + 2) * 3 ^ 3 := by ring

/-- Theorem part (1): every expression's value is at most `E` of its number of ones. -/
theorem val_le_E (e : Expr) : e.val ≤ E e.ones := by
  induction e with
  | one => exact le_rfl
  | add a b ha hb =>
    simp only [val, ones]
    exact (Nat.add_le_add ha hb).trans (E_add_le a.one_le_ones b.one_le_ones)
  | mul a b ha hb =>
    simp only [val, ones]
    exact (Nat.mul_le_mul ha hb).trans (E_mul_le a.one_le_ones b.one_le_ones)

/-- Expressions attaining `E k`. -/
def eE : ℕ → Expr
  | 0 => one
  | 1 => one
  | 2 => add one one
  | 3 => add (add one one) one
  | 4 => mul (add one one) (add one one)
  | k + 5 => mul (add (add one one) one) (eE (k + 2))

/-- Theorem part (2): `E k` is attained with exactly `k` ones. -/
theorem eE_spec : ∀ k, 1 ≤ k → (eE k).ones = k ∧ (eE k).val = E k
  | 0, h => absurd h (by decide)
  | 1, _ => ⟨rfl, rfl⟩
  | 2, _ => ⟨rfl, rfl⟩
  | 3, _ => ⟨rfl, rfl⟩
  | 4, _ => ⟨rfl, rfl⟩
  | k + 5, _ => by
    obtain ⟨h1, h2⟩ := eE_spec (k + 2) (by omega)
    refine ⟨?_, ?_⟩
    · simp only [eE, ones, h1]; omega
    · simp only [eE, val, h2]
      rw [show k + 5 = (k + 2) + 3 by omega, E_add_three (by omega)]

theorem C_E_le {k : ℕ} (hk : 1 ≤ k) : C (E k) ≤ k := by
  obtain ⟨h1, h2⟩ := eE_spec k hk
  have := C_le_ones (eE k)
  rwa [h1, h2] at this

/-- `n ≤ E (C n)` for every `n ≥ 1`. -/
theorem le_E_C {n : ℕ} (hn : 1 ≤ n) : n ≤ E (C n) := by
  obtain ⟨e, he, hc⟩ := C_spec hn
  have := val_le_E e
  rwa [he, hc] at this

/-- Theorem part (3): `E k` is the largest `n ≥ 1` with `C n ≤ k`. -/
theorem E_isGreatest {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {n : ℕ | 1 ≤ n ∧ C n ≤ k} (E k) := by
  refine ⟨⟨one_le_E k, C_E_le hk⟩, ?_⟩
  rintro n ⟨hn, hCn⟩
  exact (le_E_C hn).trans (E_mono (one_le_C hn) hCn)

/-- Theorem part (4): the Selfridge lower bound, `C n ≥ 3 log₃ n` in exact form. -/
theorem selfridge {n : ℕ} (hn : 1 ≤ n) : n ^ 3 ≤ 3 ^ C n :=
  (Nat.pow_le_pow_left (le_E_C hn) 3).trans (E_cube_le _ (one_le_C hn))

/-- Non-vacuity check: the bound is attained, `C (3^m) = 3m` for `m ≥ 1`. -/
theorem C_pow_three {m : ℕ} (hm : 1 ≤ m) : C (3 ^ m) = 3 * m := by
  apply le_antisymm
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h := C_E_le (k := 3 * j + 3) (by omega)
    rw [(E_closed j).1] at h
    simpa [show 3 * (j + 1) = 3 * j + 3 by ring] using h
  · have h := selfridge (n := 3 ^ m) (Nat.one_le_pow _ _ (by norm_num))
    rw [← pow_mul, mul_comm] at h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end AxiomIC
