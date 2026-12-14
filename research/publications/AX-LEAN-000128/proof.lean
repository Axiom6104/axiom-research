import Mathlib

/-!
# MixedCode.lean: Lemma B_C (designated-leaf cluster code) for Campbell trees. EXPLORATORY DRAFT (task 286)

Standalone. Namespaces MC and MR are VERBATIM copies of MixedRefined.lean (exp 112: `MR.val_cost2_any`
DIAGNOSTIC PASSED, axioms propext/Classical.choice/Quot.sound). New material: namespace MB (below MR).

Lemma B_C, code form (this file). For EVERY Campbell formula e there is a record list R (one record per
"free" cluster: (j, tags)) and integers A, B with
  * decR R = val e                      (right-to-left stack decoder; exactness)
  * |R| = A + 2B + 1                    (number of free clusters)
  * Σ |tags| = A + B, #zero tags = B    (A designated sums, B two-free-children sums)
  * Σ j + A ≤ leaves e                  (designated leaves are not paid for in the exponents)
  * every tag ≤ 2                       (tag t ≥ 1: designated child of value t; tag 0: two free children)
  * val e · 4^A · 3^B ≤ 2^(leaves e) · 3^A · 2^B   (two-rate cost, Lemma A_C, transported by monotonicity)
Designation is VALUE-based (a child of value ≤ 2 is designated, the left one first), so no extra normal form
(e.g. no 1+1 elimination) is needed: the code only has to reproduce values.
The counting step (|{decR R}| ≤ 2^A·C(A+B, A)·C(3m−A, m)·C(k+2m+1−2A, 2m+1−A), m = A+B) is NOT in this file.
-/

namespace MC

inductive MExpr where
  | one : MExpr
  | two : MExpr
  | add : MExpr → MExpr → MExpr
  | mul : MExpr → MExpr → MExpr

def MExpr.leaves : MExpr → ℕ
  | .one => 1
  | .two => 1
  | .add a b => a.leaves + b.leaves
  | .mul a b => a.leaves + b.leaves

def val : MExpr → ℕ
  | .one => 1
  | .two => 2
  | .add a b => val a + val b
  | .mul a b => val a * val b

def NoMulOne : MExpr → Prop
  | .one => True
  | .two => True
  | .add a b => NoMulOne a ∧ NoMulOne b
  | .mul a b => NoMulOne a ∧ NoMulOne b ∧ 2 ≤ val a ∧ 2 ≤ val b

/-- no sum node has two children of value 2 -/
def No22 : MExpr → Prop
  | .one => True
  | .two => True
  | .add a b => No22 a ∧ No22 b ∧ ¬(val a = 2 ∧ val b = 2)
  | .mul a b => No22 a ∧ No22 b

theorem val_pos : ∀ e : MExpr, 1 ≤ val e
  | .one => le_refl 1
  | .two => by show 1 ≤ 2; norm_num
  | .add a b => by
    have h1 := val_pos a
    show 1 ≤ val a + val b
    omega
  | .mul a b => by
    have h1 := val_pos a
    have h2 := val_pos b
    show 1 ≤ val a * val b
    calc 1 = 1 * 1 := by norm_num
      _ ≤ val a * val b := Nat.mul_le_mul h1 h2

theorem leaves_pos : ∀ e : MExpr, 1 ≤ e.leaves
  | .one => le_refl 1
  | .two => le_refl 1
  | .add a b => by
    have := leaves_pos a
    show 1 ≤ a.leaves + b.leaves
    omega
  | .mul a b => by
    have := leaves_pos a
    show 1 ≤ a.leaves + b.leaves
    omega

end MC

namespace MR

open MC

/-- no sum node has child values {2,3} -/
def No23 : MExpr → Prop
  | .one => True
  | .two => True
  | .add a b => No23 a ∧ No23 b ∧ ¬(val a = 2 ∧ val b = 3) ∧ ¬(val a = 3 ∧ val b = 2)
  | .mul a b => No23 a ∧ No23 b

/-- indicator: sum with a small (leaf-valued) child -/
def isA (x y : ℕ) : ℕ := if x ≤ 2 ∨ y ≤ 2 then 1 else 0
/-- indicator: sum with both children of value ≥ 3 -/
def isB (x y : ℕ) : ℕ := if x ≤ 2 ∨ y ≤ 2 then 0 else 1

def ca : MExpr → ℕ
  | .one => 0
  | .two => 0
  | .add a b => ca a + ca b + isA (val a) (val b)
  | .mul a b => ca a + ca b

def cb : MExpr → ℕ
  | .one => 0
  | .two => 0
  | .add a b => cb a + cb b + isB (val a) (val b)
  | .mul a b => cb a + cb b

/-- slack-adjusted value (the leaf 1 carries one spare bit) -/
def sl (v : ℕ) : ℕ := if v = 1 then 2 else v

theorem sl_one : sl 1 = 2 := by simp [sl]
theorem sl_two : sl 2 = 2 := by simp [sl]

theorem sl_ge2 {v : ℕ} (hv : 2 ≤ v) : sl v = v := by
  unfold sl
  split_ifs <;> omega

theorem le_sl (v : ℕ) : v ≤ sl v := by
  unfold sl
  split_ifs <;> omega

/-- local inequality, sum with a small child: (x+y)·(4/3) ≤ sl x · sl y -/
theorem keyA (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : x ≤ 2 ∨ y ≤ 2)
    (h22 : ¬(x = 2 ∧ y = 2)) (h23 : ¬(x = 2 ∧ y = 3)) (h32 : ¬(x = 3 ∧ y = 2)) :
    (x + y) * 4 ≤ 3 * (sl x * sl y) := by
  rcases (show x = 1 ∨ x = 2 ∨ 3 ≤ x by omega) with rfl | rfl | hx3 <;>
  rcases (show y = 1 ∨ y = 2 ∨ 3 ≤ y by omega) with rfl | rfl | hy3
  · norm_num [sl]
  · norm_num [sl]
  · rw [sl_one, sl_ge2 (show 2 ≤ y by omega)]
    omega
  · norm_num [sl]
  · exact absurd ⟨rfl, rfl⟩ h22
  · rw [sl_two, sl_ge2 (show 2 ≤ y by omega)]
    omega
  · rw [sl_one, sl_ge2 (show 2 ≤ x by omega)]
    omega
  · rw [sl_two, sl_ge2 (show 2 ≤ x by omega)]
    omega
  · omega

/-- local inequality, sum of two big children: (x+y)·(3/2) ≤ x·y for x, y ≥ 3 -/
theorem keyB (x y : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y) : (x + y) * 3 ≤ 2 * (x * y) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hy
  nlinarith [Nat.zero_le (p * q)]

theorem sum_key2 (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h22 : ¬(x = 2 ∧ y = 2)) (h23 : ¬(x = 2 ∧ y = 3)) (h32 : ¬(x = 3 ∧ y = 2)) :
    sl (x + y) * 4 ^ isA x y * 3 ^ isB x y ≤ 3 ^ isA x y * 2 ^ isB x y * (sl x * sl y) := by
  rw [sl_ge2 (show 2 ≤ x + y by omega)]
  unfold isA isB
  split_ifs with hc
  · have k := keyA x y hx hy hc h22 h23 h32
    simp only [pow_one, pow_zero, mul_one]
    linarith
  · have hx3 : 3 ≤ x := by omega
    have hy3 : 3 ≤ y := by omega
    have k := keyB x y hx3 hy3
    rw [sl_ge2 (show 2 ≤ x by omega), sl_ge2 (show 2 ≤ y by omega)]
    simp only [pow_one, pow_zero, mul_one, one_mul]
    linarith

/-- Lemma A_C (two-rate cost), slack form. -/
theorem cost2 : ∀ e : MExpr, NoMulOne e → No22 e → No23 e →
    sl (val e) * 4 ^ ca e * 3 ^ cb e ≤ 2 ^ e.leaves * 3 ^ ca e * 2 ^ cb e
  | .one, _, _, _ => by
    show sl 1 * 4 ^ 0 * 3 ^ 0 ≤ 2 ^ 1 * 3 ^ 0 * 2 ^ 0
    norm_num [sl]
  | .two, _, _, _ => by
    show sl 2 * 4 ^ 0 * 3 ^ 0 ≤ 2 ^ 1 * 3 ^ 0 * 2 ^ 0
    norm_num [sl]
  | .mul a b, h1, h2, h3 => by
    obtain ⟨ha, hb, h2a, h2b⟩ := (show NoMulOne a ∧ NoMulOne b ∧ 2 ≤ val a ∧ 2 ≤ val b from h1)
    obtain ⟨na, nb⟩ := (show No22 a ∧ No22 b from h2)
    obtain ⟨ta, tb⟩ := (show No23 a ∧ No23 b from h3)
    have iha := cost2 a ha na ta
    have ihb := cost2 b hb nb tb
    have h4 : 4 ≤ val a * val b :=
      le_trans (by norm_num) (Nat.mul_le_mul h2a h2b)
    have hprod : sl (val a * val b) ≤ sl (val a) * sl (val b) := by
      rw [sl_ge2 (le_trans (by norm_num) h4)]
      exact Nat.mul_le_mul (le_sl _) (le_sl _)
    show sl (val a * val b) * 4 ^ (ca a + ca b) * 3 ^ (cb a + cb b)
        ≤ 2 ^ (a.leaves + b.leaves) * 3 ^ (ca a + ca b) * 2 ^ (cb a + cb b)
    calc sl (val a * val b) * 4 ^ (ca a + ca b) * 3 ^ (cb a + cb b)
        ≤ (sl (val a) * sl (val b)) * 4 ^ (ca a + ca b) * 3 ^ (cb a + cb b) :=
          Nat.mul_le_mul (Nat.mul_le_mul hprod le_rfl) le_rfl
      _ = (sl (val a) * 4 ^ ca a * 3 ^ cb a) * (sl (val b) * 4 ^ ca b * 3 ^ cb b) := by ring
      _ ≤ (2 ^ a.leaves * 3 ^ ca a * 2 ^ cb a) * (2 ^ b.leaves * 3 ^ ca b * 2 ^ cb b) :=
          Nat.mul_le_mul iha ihb
      _ = 2 ^ (a.leaves + b.leaves) * 3 ^ (ca a + ca b) * 2 ^ (cb a + cb b) := by ring
  | .add a b, h1, h2, h3 => by
    obtain ⟨ha, hb⟩ := (show NoMulOne a ∧ NoMulOne b from h1)
    obtain ⟨na, nb, h22⟩ := (show No22 a ∧ No22 b ∧ ¬(val a = 2 ∧ val b = 2) from h2)
    obtain ⟨ta, tb, h23, h32⟩ := (show No23 a ∧ No23 b ∧ ¬(val a = 2 ∧ val b = 3) ∧
        ¬(val a = 3 ∧ val b = 2) from h3)
    have iha := cost2 a ha na ta
    have ihb := cost2 b hb nb tb
    have key := sum_key2 (val a) (val b) (val_pos a) (val_pos b) h22 h23 h32
    show sl (val a + val b) * 4 ^ (ca a + ca b + isA (val a) (val b)) *
          3 ^ (cb a + cb b + isB (val a) (val b))
        ≤ 2 ^ (a.leaves + b.leaves) * 3 ^ (ca a + ca b + isA (val a) (val b)) *
          2 ^ (cb a + cb b + isB (val a) (val b))
    generalize isA (val a) (val b) = α at key ⊢
    generalize isB (val a) (val b) = β at key ⊢
    generalize sl (val a + val b) = s at key ⊢
    calc s * 4 ^ (ca a + ca b + α) * 3 ^ (cb a + cb b + β)
        = (s * 4 ^ α * 3 ^ β) * ((4 ^ ca a * 3 ^ cb a) * (4 ^ ca b * 3 ^ cb b)) := by ring
      _ ≤ (3 ^ α * 2 ^ β * (sl (val a) * sl (val b))) *
            ((4 ^ ca a * 3 ^ cb a) * (4 ^ ca b * 3 ^ cb b)) :=
          Nat.mul_le_mul key le_rfl
      _ = 3 ^ α * 2 ^ β *
            ((sl (val a) * 4 ^ ca a * 3 ^ cb a) * (sl (val b) * 4 ^ ca b * 3 ^ cb b)) := by ring
      _ ≤ 3 ^ α * 2 ^ β *
            ((2 ^ a.leaves * 3 ^ ca a * 2 ^ cb a) * (2 ^ b.leaves * 3 ^ ca b * 2 ^ cb b)) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul iha ihb)
      _ = 2 ^ (a.leaves + b.leaves) * 3 ^ (ca a + ca b + α) * 2 ^ (cb a + cb b + β) := by ring

/-! ### Normalisation nf2: drop ×1, 2+2 → 2·2, 2+3 → 2·2+1 (value preserved, leaves do not increase) -/

theorem leaves_ge2 : ∀ e : MExpr, 3 ≤ val e → 2 ≤ e.leaves
  | .one, h => by simp [val] at h
  | .two, h => by simp [val] at h
  | .add a b, _ => by
    have := leaves_pos a
    have := leaves_pos b
    show 2 ≤ a.leaves + b.leaves
    omega
  | .mul a b, _ => by
    have := leaves_pos a
    have := leaves_pos b
    show 2 ≤ a.leaves + b.leaves
    omega

def nf2 : MExpr → MExpr
  | .one => .one
  | .two => .two
  | .add a b =>
    if val (nf2 a) = 2 ∧ val (nf2 b) = 2 then .mul .two .two
    else if (val (nf2 a) = 2 ∧ val (nf2 b) = 3) ∨ (val (nf2 a) = 3 ∧ val (nf2 b) = 2) then
      .add (.mul .two .two) .one
    else .add (nf2 a) (nf2 b)
  | .mul a b =>
    if val (nf2 a) = 1 then nf2 b else if val (nf2 b) = 1 then nf2 a else .mul (nf2 a) (nf2 b)

theorem nf2_val : ∀ e : MExpr, val (nf2 e) = val e
  | .one => rfl
  | .two => rfl
  | .add a b => by
    have ha := nf2_val a
    have hb := nf2_val b
    simp only [nf2]
    split_ifs with h h'
    · obtain ⟨h1, h2⟩ := h
      show 2 * 2 = val a + val b
      omega
    · show 2 * 2 + 1 = val a + val b
      omega
    · show val (nf2 a) + val (nf2 b) = val a + val b
      omega
  | .mul a b => by
    have ha := nf2_val a
    have hb := nf2_val b
    simp only [nf2]
    split_ifs with h1 h2
    · show val (nf2 b) = val a * val b
      rw [hb, ← ha, h1, one_mul]
    · show val (nf2 a) = val a * val b
      rw [ha, ← hb, h2, mul_one]
    · show val (nf2 a) * val (nf2 b) = val a * val b
      rw [ha, hb]

theorem nf2_leaves : ∀ e : MExpr, (nf2 e).leaves ≤ e.leaves
  | .one => le_refl _
  | .two => le_refl _
  | .add a b => by
    have ha := nf2_leaves a
    have hb := nf2_leaves b
    have pa := leaves_pos (nf2 a)
    have pb := leaves_pos (nf2 b)
    simp only [nf2]
    split_ifs with h h'
    · show 1 + 1 ≤ a.leaves + b.leaves
      omega
    · show 1 + 1 + 1 ≤ a.leaves + b.leaves
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := leaves_ge2 (nf2 b) (by omega)
        omega
      · have := leaves_ge2 (nf2 a) (by omega)
        omega
    · show (nf2 a).leaves + (nf2 b).leaves ≤ a.leaves + b.leaves
      omega
  | .mul a b => by
    have ha := nf2_leaves a
    have hb := nf2_leaves b
    simp only [nf2]
    split_ifs
    · show (nf2 b).leaves ≤ a.leaves + b.leaves
      omega
    · show (nf2 a).leaves ≤ a.leaves + b.leaves
      omega
    · show (nf2 a).leaves + (nf2 b).leaves ≤ a.leaves + b.leaves
      omega

theorem nf2_noMulOne : ∀ e : MExpr, NoMulOne (nf2 e)
  | .one => trivial
  | .two => trivial
  | .add a b => by
    have ha := nf2_noMulOne a
    have hb := nf2_noMulOne b
    simp only [nf2]
    split_ifs
    · show True ∧ True ∧ 2 ≤ 2 ∧ 2 ≤ 2
      exact ⟨trivial, trivial, le_refl 2, le_refl 2⟩
    · show (True ∧ True ∧ 2 ≤ 2 ∧ 2 ≤ 2) ∧ True
      exact ⟨⟨trivial, trivial, le_refl 2, le_refl 2⟩, trivial⟩
    · show NoMulOne (nf2 a) ∧ NoMulOne (nf2 b)
      exact ⟨ha, hb⟩
  | .mul a b => by
    have ha := nf2_noMulOne a
    have hb := nf2_noMulOne b
    have pa := val_pos (nf2 a)
    have pb := val_pos (nf2 b)
    simp only [nf2]
    split_ifs with h1 h2
    · exact hb
    · exact ha
    · show NoMulOne (nf2 a) ∧ NoMulOne (nf2 b) ∧ 2 ≤ val (nf2 a) ∧ 2 ≤ val (nf2 b)
      exact ⟨ha, hb, by omega, by omega⟩

theorem nf2_no22 : ∀ e : MExpr, No22 (nf2 e)
  | .one => trivial
  | .two => trivial
  | .add a b => by
    have ha := nf2_no22 a
    have hb := nf2_no22 b
    simp only [nf2]
    split_ifs with h h'
    · show True ∧ True
      exact ⟨trivial, trivial⟩
    · show (True ∧ True) ∧ True ∧ ¬(2 * 2 = 2 ∧ 1 = 2)
      exact ⟨⟨trivial, trivial⟩, trivial, by decide⟩
    · show No22 (nf2 a) ∧ No22 (nf2 b) ∧ ¬(val (nf2 a) = 2 ∧ val (nf2 b) = 2)
      exact ⟨ha, hb, h⟩
  | .mul a b => by
    have ha := nf2_no22 a
    have hb := nf2_no22 b
    simp only [nf2]
    split_ifs
    · exact hb
    · exact ha
    · show No22 (nf2 a) ∧ No22 (nf2 b)
      exact ⟨ha, hb⟩

theorem nf2_no23 : ∀ e : MExpr, No23 (nf2 e)
  | .one => trivial
  | .two => trivial
  | .add a b => by
    have ha := nf2_no23 a
    have hb := nf2_no23 b
    simp only [nf2]
    split_ifs with h h'
    · show True ∧ True
      exact ⟨trivial, trivial⟩
    · show (True ∧ True) ∧ True ∧ ¬(2 * 2 = 2 ∧ 1 = 3) ∧ ¬(2 * 2 = 3 ∧ 1 = 2)
      exact ⟨⟨trivial, trivial⟩, trivial, by decide, by decide⟩
    · show No23 (nf2 a) ∧ No23 (nf2 b) ∧ ¬(val (nf2 a) = 2 ∧ val (nf2 b) = 3) ∧
          ¬(val (nf2 a) = 3 ∧ val (nf2 b) = 2)
      exact ⟨ha, hb, fun hh => h' (Or.inl hh), fun hh => h' (Or.inr hh)⟩
  | .mul a b => by
    have ha := nf2_no23 a
    have hb := nf2_no23 b
    simp only [nf2]
    split_ifs
    · exact hb
    · exact ha
    · show No23 (nf2 a) ∧ No23 (nf2 b)
      exact ⟨ha, hb⟩

/-- Hypothesis-free two-rate cost bound for EVERY Campbell formula e:
    val e · 4^a · 3^b ≤ 2^(leaves e) · 3^a · 2^b with (a, b) = (ca, cb) of nf2 e. -/
theorem val_cost2_any (e : MExpr) :
    val e * 4 ^ ca (nf2 e) * 3 ^ cb (nf2 e) ≤ 2 ^ e.leaves * 3 ^ ca (nf2 e) * 2 ^ cb (nf2 e) := by
  have h := cost2 (nf2 e) (nf2_noMulOne e) (nf2_no22 e) (nf2_no23 e)
  rw [nf2_val] at h
  calc val e * 4 ^ ca (nf2 e) * 3 ^ cb (nf2 e)
      ≤ sl (val e) * 4 ^ ca (nf2 e) * 3 ^ cb (nf2 e) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_sl _) le_rfl) le_rfl
    _ ≤ 2 ^ (nf2 e).leaves * 3 ^ ca (nf2 e) * 2 ^ cb (nf2 e) := h
    _ ≤ 2 ^ e.leaves * 3 ^ ca (nf2 e) * 2 ^ cb (nf2 e) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (nf2_leaves e)) le_rfl)
          le_rfl

end MR

/-! ## Part MB (NEW, task 286): Lemma B_C, the designated-leaf cluster code -/

namespace MB

open MC MR

/-- `if_pos`/`if_neg` are deprecated in the pinned Mathlib (exp 107); these are the DC1 replacements. -/
theorem ite_pos' {α : Sort _} {p : Prop} {_ : Decidable p} {x y : α} (h : p) : (if p then x else y) = x := by
  split
  · rfl
  · contradiction
theorem ite_neg' {α : Sort _} {p : Prop} {_ : Decidable p} {x y : α} (h : ¬p) : (if p then x else y) = y := by
  split
  · contradiction
  · rfl

/-! ### decoder primitives

A frontier sum of a cluster is stored as (t, x, y): t = 0 means two free children of values x, y;
t ≥ 1 means a designated child of value t and one free child of value x (y unused). -/

/-- pop according to a tag list: tag 0 pops x y and contributes x + y; tag t+1 pops x and contributes x + (t+1) -/
def pq : List ℕ → List ℕ → ℕ × List ℕ
  | [], s => (1, s)
  | 0 :: ts, x :: y :: s => ((x + y) * (pq ts s).1, (pq ts s).2)
  | (t + 1) :: ts, x :: s => ((x + (t + 1)) * (pq ts s).1, (pq ts s).2)
  | _ :: _, _ => (0, [])

theorem pq_zero (ts : List ℕ) (x y : ℕ) (s : List ℕ) :
    pq (0 :: ts) (x :: y :: s) = ((x + y) * (pq ts s).1, (pq ts s).2) := rfl
theorem pq_succ (t : ℕ) (ts : List ℕ) (x : ℕ) (s : List ℕ) :
    pq ((t + 1) :: ts) (x :: s) = ((x + (t + 1)) * (pq ts s).1, (pq ts s).2) := rfl

/-- stack contents produced by the children of the frontier sums -/
def sflat : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (0, x, y) :: r => x :: y :: sflat r
  | (_ + 1, x, _) :: r => x :: sflat r

/-- product of the frontier sums -/
def prodq : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (0, x, y) :: r => (x + y) * prodq r
  | (t + 1, x, _) :: r => (x + (t + 1)) * prodq r

def tgs (l : List (ℕ × ℕ × ℕ)) : List ℕ := l.map (fun p => p.1)

theorem tgs_cons (p : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : tgs (p :: l) = p.1 :: tgs l := rfl

theorem tgs_append (l1 l2 : List (ℕ × ℕ × ℕ)) : tgs (l1 ++ l2) = tgs l1 ++ tgs l2 := by
  induction l1 with
  | nil => rfl
  | cons p t ih => rw [List.cons_append, tgs_cons, tgs_cons, ih, List.cons_append]

theorem length_tgs (l : List (ℕ × ℕ × ℕ)) : (tgs l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p t ih => rw [tgs_cons, List.length_cons, List.length_cons, ih]

theorem pq_flat (ps : List (ℕ × ℕ × ℕ)) : ∀ s, pq (tgs ps) (sflat ps ++ s) = (prodq ps, s) := by
  induction ps with
  | nil => intro s; rfl
  | cons p r ih =>
    intro s
    obtain ⟨t, x, y⟩ := p
    cases t with
    | zero =>
      show pq (0 :: tgs r) (x :: y :: (sflat r ++ s)) = ((x + y) * prodq r, s)
      simp only [pq_zero, ih]
    | succ t =>
      show pq ((t + 1) :: tgs r) (x :: (sflat r ++ s)) = ((x + (t + 1)) * prodq r, s)
      simp only [pq_succ, ih]

theorem pq_flat_fst (ps : List (ℕ × ℕ × ℕ)) (s : List ℕ) :
    (pq (tgs ps) (sflat ps ++ s)).1 = prodq ps :=
  congrArg Prod.fst (pq_flat ps s)
theorem pq_flat_snd (ps : List (ℕ × ℕ × ℕ)) (s : List ℕ) :
    (pq (tgs ps) (sflat ps ++ s)).2 = s :=
  congrArg Prod.snd (pq_flat ps s)

theorem sflat_append (l1 l2 : List (ℕ × ℕ × ℕ)) : sflat (l1 ++ l2) = sflat l1 ++ sflat l2 := by
  induction l1 with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨u, x, y⟩ := p
    cases u with
    | zero =>
      show x :: y :: sflat (t ++ l2) = x :: y :: (sflat t ++ sflat l2)
      rw [ih]
    | succ u =>
      show x :: sflat (t ++ l2) = x :: (sflat t ++ sflat l2)
      rw [ih]

theorem prodq_append (l1 l2 : List (ℕ × ℕ × ℕ)) : prodq (l1 ++ l2) = prodq l1 * prodq l2 := by
  induction l1 with
  | nil => exact (Nat.one_mul _).symm
  | cons p t ih =>
    obtain ⟨u, x, y⟩ := p
    cases u with
    | zero =>
      show (x + y) * prodq (t ++ l2) = (x + y) * prodq t * prodq l2
      rw [ih]
      ring
    | succ u =>
      show (x + (u + 1)) * prodq (t ++ l2) = (x + (u + 1)) * prodq t * prodq l2
      rw [ih]
      ring

/-! ### the record of a frontier sum (value-based designation) -/

def sumRec (x y : ℕ) : ℕ × ℕ × ℕ :=
  if x ≤ 2 then (x, y, 0) else if y ≤ 2 then (y, x, 0) else (0, x, y)

theorem sumRec_a {x y : ℕ} (h : x ≤ 2) : sumRec x y = (x, y, 0) := by
  unfold sumRec
  rw [ite_pos' h]
theorem sumRec_b {x y : ℕ} (h : ¬x ≤ 2) (h' : y ≤ 2) : sumRec x y = (y, x, 0) := by
  unfold sumRec
  rw [ite_neg' h, ite_pos' h']
theorem sumRec_c {x y : ℕ} (h : ¬x ≤ 2) (h' : ¬y ≤ 2) : sumRec x y = (0, x, y) := by
  unfold sumRec
  rw [ite_neg' h, ite_neg' h']

theorem sumRec_tag (x y : ℕ) : (sumRec x y).1 ≤ 2 := by
  by_cases h1 : x ≤ 2
  · rw [sumRec_a h1]
    exact h1
  · by_cases h2 : y ≤ 2
    · rw [sumRec_b h1 h2]
      exact h2
    · rw [sumRec_c h1 h2]
      exact Nat.zero_le 2

theorem prodq_one {t x y : ℕ} (ht : 1 ≤ t) : prodq [(t, x, y)] = x + t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  show (x + (u + 1)) * 1 = x + (u + 1)
  exact Nat.mul_one _
theorem prodq_zero (x y : ℕ) : prodq [(0, x, y)] = (x + y) * 1 := rfl
theorem sflat_one {t x y : ℕ} (ht : 1 ≤ t) (s : List ℕ) : sflat [(t, x, y)] ++ s = x :: s := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rfl
theorem sflat_zero (x y : ℕ) (s : List ℕ) : sflat [(0, x, y)] ++ s = x :: y :: s := rfl

/-! ### cluster data -/

/-- frontier sums of the cluster of e -/
def fr : MExpr → List (ℕ × ℕ × ℕ)
  | .one => []
  | .two => []
  | .add a b => [sumRec (val a) (val b)]
  | .mul a b => fr a ++ fr b

/-- number of leaves 2 in the ×-part of the cluster (a leaf 1 in a ×-part contributes nothing) -/
def cj : MExpr → ℕ
  | .one => 0
  | .two => 1
  | .add _ _ => 0
  | .mul a b => cj a + cj b

/-- the cluster record: (exponent j, tag list) -/
def hdr (e : MExpr) : ℕ × List ℕ := (cj e, tgs (fr e))

/-- records of the free clusters strictly below the cluster of e, in preorder -/
def kidsT : MExpr → List (ℕ × List ℕ)
  | .one => []
  | .two => []
  | .add a b =>
    if val a ≤ 2 then hdr b :: kidsT b
    else if val b ≤ 2 then hdr a :: kidsT a
    else (hdr a :: kidsT a) ++ (hdr b :: kidsT b)
  | .mul a b => kidsT a ++ kidsT b

theorem kidsT_add (a b : MExpr) : kidsT (.add a b) =
    (if val a ≤ 2 then hdr b :: kidsT b
    else if val b ≤ 2 then hdr a :: kidsT a
    else (hdr a :: kidsT a) ++ (hdr b :: kidsT b)) := rfl

def codeR (e : MExpr) : List (ℕ × List ℕ) := hdr e :: kidsT e

/-- decoder step: pop the frontier-sum data of one record, push 2^j · ∏ (sums) -/
def step (h : ℕ × List ℕ) (s : List ℕ) : List ℕ := (2 ^ h.1 * (pq h.2 s).1) :: (pq h.2 s).2

def decR (R : List (ℕ × List ℕ)) : ℕ := (R.foldr step []).headD 0

/-- value of a cluster: 2^j · ∏ (frontier sums) -/
theorem val_decomp : ∀ e : MExpr, val e = 2 ^ cj e * prodq (fr e)
  | .one => by decide
  | .two => by decide
  | .add a b => by
    show val a + val b = 2 ^ 0 * prodq [sumRec (val a) (val b)]
    by_cases h1 : val a ≤ 2
    · rw [sumRec_a h1, prodq_one (val_pos a)]
      ring
    · by_cases h2 : val b ≤ 2
      · rw [sumRec_b h1 h2, prodq_one (val_pos b)]
        ring
      · rw [sumRec_c h1 h2, prodq_zero]
        ring
  | .mul a b => by
    show val a * val b = 2 ^ (cj a + cj b) * prodq (fr a ++ fr b)
    rw [prodq_append, val_decomp a, val_decomp b]
    ring

theorem code_of_kids (e : MExpr) (hK : ∀ s, (kidsT e).foldr step s = sflat (fr e) ++ s) (s : List ℕ) :
    (hdr e :: kidsT e).foldr step s = val e :: s := by
  have h1 : (hdr e :: kidsT e).foldr step s = step (hdr e) ((kidsT e).foldr step s) := rfl
  have h2 : step (hdr e) (sflat (fr e) ++ s) =
      (2 ^ cj e * (pq (tgs (fr e)) (sflat (fr e) ++ s)).1) ::
        (pq (tgs (fr e)) (sflat (fr e) ++ s)).2 := rfl
  rw [h1, hK, h2, pq_flat_fst, pq_flat_snd, val_decomp e]

theorem foldr_kids (e : MExpr) : ∀ s, (kidsT e).foldr step s = sflat (fr e) ++ s := by
  induction e with
  | one => exact fun _ => rfl
  | two => exact fun _ => rfl
  | add a b iha ihb =>
    intro s
    have hf : fr (.add a b) = [sumRec (val a) (val b)] := rfl
    by_cases h1 : val a ≤ 2
    · rw [kidsT_add, ite_pos' h1, hf, sumRec_a h1, sflat_one (val_pos a)]
      exact code_of_kids b ihb s
    · by_cases h2 : val b ≤ 2
      · rw [kidsT_add, ite_neg' h1, ite_pos' h2, hf, sumRec_b h1 h2, sflat_one (val_pos b)]
        exact code_of_kids a iha s
      · rw [kidsT_add, ite_neg' h1, ite_neg' h2, hf, sumRec_c h1 h2, sflat_zero, List.foldr_append,
          code_of_kids b ihb, code_of_kids a iha]
  | mul a b iha ihb =>
    intro s
    show (kidsT a ++ kidsT b).foldr step s = sflat (fr a ++ fr b) ++ s
    rw [List.foldr_append, ihb s, iha, sflat_append, List.append_assoc]

/-- exactness of the code -/
theorem dec_code (e : MExpr) : decR (codeR e) = val e := by
  have h : (codeR e).foldr step [] = [val e] := code_of_kids e (foldr_kids e) []
  calc decR (codeR e) = ([val e] : List ℕ).headD 0 := by
        unfold decR
        rw [h]
    _ = val e := rfl

/-! ### statistics of the code -/

/-- number of zero tags -/
def zc : List ℕ → ℕ
  | [] => 0
  | 0 :: l => zc l + 1
  | (_ + 1) :: l => zc l

theorem zc_append (l1 l2 : List ℕ) : zc (l1 ++ l2) = zc l1 + zc l2 := by
  induction l1 with
  | nil => show zc l2 = 0 + zc l2; omega
  | cons t l ih =>
    cases t with
    | zero =>
      show zc (l ++ l2) + 1 = zc l + 1 + zc l2
      omega
    | succ t =>
      show zc (l ++ l2) = zc l + zc l2
      exact ih

theorem zc_single {v : ℕ} (hv : 1 ≤ v) : zc [v] = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  rfl

/-- Σ j over records -/
def jsum : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | h :: R => h.1 + jsum R
/-- Σ (number of tags) over records -/
def rsum : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | h :: R => h.2.length + rsum R
/-- Σ (number of zero tags) over records -/
def zsum : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | h :: R => zc h.2 + zsum R

theorem jsum_append (l1 l2 : List (ℕ × List ℕ)) : jsum (l1 ++ l2) = jsum l1 + jsum l2 := by
  induction l1 with
  | nil => show jsum l2 = 0 + jsum l2; omega
  | cons h t ih =>
    show h.1 + jsum (t ++ l2) = h.1 + jsum t + jsum l2
    omega
theorem rsum_append (l1 l2 : List (ℕ × List ℕ)) : rsum (l1 ++ l2) = rsum l1 + rsum l2 := by
  induction l1 with
  | nil => show rsum l2 = 0 + rsum l2; omega
  | cons h t ih =>
    show h.2.length + rsum (t ++ l2) = h.2.length + rsum t + rsum l2
    omega
theorem zsum_append (l1 l2 : List (ℕ × List ℕ)) : zsum (l1 ++ l2) = zsum l1 + zsum l2 := by
  induction l1 with
  | nil => show zsum l2 = 0 + zsum l2; omega
  | cons h t ih =>
    show zc h.2 + zsum (t ++ l2) = zc h.2 + zsum t + zsum l2
    omega

/-- number of designated sums seen by the code -/
def dA : MExpr → ℕ
  | .one => 0
  | .two => 0
  | .add a b => if val a ≤ 2 then dA b + 1 else if val b ≤ 2 then dA a + 1 else dA a + dA b
  | .mul a b => dA a + dA b

/-- number of two-free-children sums seen by the code -/
def dB : MExpr → ℕ
  | .one => 0
  | .two => 0
  | .add a b => if val a ≤ 2 then dB b else if val b ≤ 2 then dB a else dB a + dB b + 1
  | .mul a b => dB a + dB b

theorem dA_add (a b : MExpr) :
    dA (.add a b) = (if val a ≤ 2 then dA b + 1 else if val b ≤ 2 then dA a + 1 else dA a + dA b) := rfl
theorem dB_add (a b : MExpr) :
    dB (.add a b) = (if val a ≤ 2 then dB b else if val b ≤ 2 then dB a else dB a + dB b + 1) := rfl

theorem stats : ∀ e : MExpr,
    (kidsT e).length = dA e + 2 * dB e ∧ rsum (hdr e :: kidsT e) = dA e + dB e ∧
    zsum (hdr e :: kidsT e) = dB e ∧ jsum (hdr e :: kidsT e) + dA e ≤ e.leaves := by
  intro e
  induction e with
  | one => exact ⟨by decide, by decide, by decide, by decide⟩
  | two => exact ⟨by decide, by decide, by decide, by decide⟩
  | add a b iha ihb =>
    obtain ⟨la, ra, za, ja⟩ := iha
    obtain ⟨lb, rb, zb, jb⟩ := ihb
    have hl : (MExpr.add a b).leaves = a.leaves + b.leaves := rfl
    by_cases h1 : val a ≤ 2
    · have pa := leaves_pos a
      have hk : kidsT (.add a b) = hdr b :: kidsT b := by rw [kidsT_add, ite_pos' h1]
      have hd : hdr (.add a b) = (0, [val a]) := by
        show (0, [(sumRec (val a) (val b)).1]) = (0, [val a])
        simp only [sumRec_a h1]
      have hA : dA (.add a b) = dA b + 1 := by rw [dA_add, ite_pos' h1]
      have hB : dB (.add a b) = dB b := by rw [dB_add, ite_pos' h1]
      rw [hk, hd, hA, hB, hl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (kidsT b).length + 1 = dA b + 1 + 2 * dB b
        omega
      · show [val a].length + rsum (hdr b :: kidsT b) = dA b + 1 + dB b
        rw [List.length_singleton]
        omega
      · show zc [val a] + zsum (hdr b :: kidsT b) = dB b
        rw [zc_single (val_pos a)]
        omega
      · show 0 + jsum (hdr b :: kidsT b) + (dA b + 1) ≤ a.leaves + b.leaves
        omega
    · by_cases h2 : val b ≤ 2
      · have pb := leaves_pos b
        have hk : kidsT (.add a b) = hdr a :: kidsT a := by rw [kidsT_add, ite_neg' h1, ite_pos' h2]
        have hd : hdr (.add a b) = (0, [val b]) := by
          show (0, [(sumRec (val a) (val b)).1]) = (0, [val b])
          simp only [sumRec_b h1 h2]
        have hA : dA (.add a b) = dA a + 1 := by rw [dA_add, ite_neg' h1, ite_pos' h2]
        have hB : dB (.add a b) = dB a := by rw [dB_add, ite_neg' h1, ite_pos' h2]
        rw [hk, hd, hA, hB, hl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · show (kidsT a).length + 1 = dA a + 1 + 2 * dB a
          omega
        · show [val b].length + rsum (hdr a :: kidsT a) = dA a + 1 + dB a
          rw [List.length_singleton]
          omega
        · show zc [val b] + zsum (hdr a :: kidsT a) = dB a
          rw [zc_single (val_pos b)]
          omega
        · show 0 + jsum (hdr a :: kidsT a) + (dA a + 1) ≤ a.leaves + b.leaves
          omega
      · have hk : kidsT (.add a b) = (hdr a :: kidsT a) ++ (hdr b :: kidsT b) := by
          rw [kidsT_add, ite_neg' h1, ite_neg' h2]
        have hd : hdr (.add a b) = (0, [0]) := by
          show (0, [(sumRec (val a) (val b)).1]) = (0, [0])
          simp only [sumRec_c h1 h2]
        have hA : dA (.add a b) = dA a + dA b := by rw [dA_add, ite_neg' h1, ite_neg' h2]
        have hB : dB (.add a b) = dB a + dB b + 1 := by rw [dB_add, ite_neg' h1, ite_neg' h2]
        rw [hk, hd, hA, hB, hl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.length_append, List.length_cons, List.length_cons]
          omega
        · show [0].length + rsum ((hdr a :: kidsT a) ++ (hdr b :: kidsT b)) = dA a + dA b + (dB a + dB b + 1)
          rw [List.length_singleton, rsum_append]
          omega
        · show zc [0] + zsum ((hdr a :: kidsT a) ++ (hdr b :: kidsT b)) = dB a + dB b + 1
          have z0 : zc [0] = 1 := rfl
          rw [zsum_append, z0]
          omega
        · show 0 + jsum ((hdr a :: kidsT a) ++ (hdr b :: kidsT b)) + (dA a + dA b) ≤ a.leaves + b.leaves
          rw [jsum_append]
          omega
  | mul a b iha ihb =>
    obtain ⟨la, ra, za, ja⟩ := iha
    obtain ⟨lb, rb, zb, jb⟩ := ihb
    have ra' : (tgs (fr a)).length + rsum (kidsT a) = dA a + dB a := ra
    have rb' : (tgs (fr b)).length + rsum (kidsT b) = dA b + dB b := rb
    have za' : zc (tgs (fr a)) + zsum (kidsT a) = dB a := za
    have zb' : zc (tgs (fr b)) + zsum (kidsT b) = dB b := zb
    have ja' : cj a + jsum (kidsT a) + dA a ≤ a.leaves := ja
    have jb' : cj b + jsum (kidsT b) + dA b ≤ b.leaves := jb
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (kidsT a ++ kidsT b).length = dA a + dA b + 2 * (dB a + dB b)
      rw [List.length_append]
      omega
    · show (tgs (fr a ++ fr b)).length + rsum (kidsT a ++ kidsT b) = dA a + dA b + (dB a + dB b)
      rw [tgs_append, List.length_append, rsum_append]
      omega
    · show zc (tgs (fr a ++ fr b)) + zsum (kidsT a ++ kidsT b) = dB a + dB b
      rw [tgs_append, zc_append, zsum_append]
      omega
    · show cj a + cj b + jsum (kidsT a ++ kidsT b) + (dA a + dA b) ≤ a.leaves + b.leaves
      rw [jsum_append]
      omega

/-- the code sees no more designated / two-child sums than the cost lemma counts -/
theorem dAB_le : ∀ e : MExpr, dA e ≤ ca e ∧ dB e ≤ cb e := by
  intro e
  induction e with
  | one => exact ⟨by decide, by decide⟩
  | two => exact ⟨by decide, by decide⟩
  | add a b iha ihb =>
    obtain ⟨a1, a2⟩ := iha
    obtain ⟨b1, b2⟩ := ihb
    have hca : ca (.add a b) = ca a + ca b + isA (val a) (val b) := rfl
    have hcb : cb (.add a b) = cb a + cb b + isB (val a) (val b) := rfl
    rw [hca, hcb, dA_add, dB_add]
    unfold isA isB
    split_ifs <;> omega
  | mul a b iha ihb =>
    obtain ⟨a1, a2⟩ := iha
    obtain ⟨b1, b2⟩ := ihb
    show dA a + dA b ≤ ca a + ca b ∧ dB a + dB b ≤ cb a + cb b
    exact ⟨Nat.add_le_add a1 b1, Nat.add_le_add a2 b2⟩

/-! ### tags lie in {0, 1, 2} -/

theorem fr_tags : ∀ e : MExpr, ∀ t ∈ tgs (fr e), t ≤ 2 := by
  intro e
  induction e with
  | one =>
    intro t ht
    have h' : t ∈ ([] : List ℕ) := ht
    simp at h'
  | two =>
    intro t ht
    have h' : t ∈ ([] : List ℕ) := ht
    simp at h'
  | add a b _ _ =>
    intro t ht
    have h1 : t ∈ [(sumRec (val a) (val b)).1] := ht
    rw [List.mem_singleton] at h1
    rw [h1]
    exact sumRec_tag _ _
  | mul a b iha ihb =>
    intro t ht
    have h1 : t ∈ tgs (fr a) ++ tgs (fr b) := by
      rw [← tgs_append]
      exact ht
    rcases List.mem_append.mp h1 with h | h
    · exact iha t h
    · exact ihb t h

theorem kids_tags : ∀ e : MExpr, ∀ h ∈ kidsT e, ∀ t ∈ h.2, t ≤ 2 := by
  intro e
  induction e with
  | one =>
    intro h hh
    have h' : h ∈ ([] : List (ℕ × List ℕ)) := hh
    simp at h'
  | two =>
    intro h hh
    have h' : h ∈ ([] : List (ℕ × List ℕ)) := hh
    simp at h'
  | add a b iha ihb =>
    intro h hh
    have ca' : ∀ h' ∈ hdr a :: kidsT a, ∀ t ∈ h'.2, t ≤ 2 := by
      intro h' hh'
      rcases List.mem_cons.mp hh' with rfl | hk
      · exact fr_tags a
      · exact iha h' hk
    have cb' : ∀ h' ∈ hdr b :: kidsT b, ∀ t ∈ h'.2, t ≤ 2 := by
      intro h' hh'
      rcases List.mem_cons.mp hh' with rfl | hk
      · exact fr_tags b
      · exact ihb h' hk
    rw [kidsT_add] at hh
    split_ifs at hh
    · exact cb' h hh
    · exact ca' h hh
    · rcases List.mem_append.mp hh with hk | hk
      · exact ca' h hk
      · exact cb' h hk
  | mul a b iha ihb =>
    intro h hh
    have hh' : h ∈ kidsT a ++ kidsT b := hh
    rcases List.mem_append.mp hh' with hk | hk
    · exact iha h hk
    · exact ihb h hk

theorem code_tags (e : MExpr) : ∀ h ∈ codeR e, ∀ t ∈ h.2, t ≤ 2 := by
  intro h hh
  have hh' : h ∈ hdr e :: kidsT e := hh
  rcases List.mem_cons.mp hh' with rfl | hk
  · exact fr_tags e
  · exact kids_tags e h hk

/-! ### Lemma B_C (code form) and the combination with Lemma A_C -/

theorem code_spec (e : MExpr) :
    decR (codeR e) = val e ∧ (codeR e).length = dA e + 2 * dB e + 1 ∧
    rsum (codeR e) = dA e + dB e ∧ zsum (codeR e) = dB e ∧ jsum (codeR e) + dA e ≤ e.leaves ∧
    (∀ h ∈ codeR e, ∀ t ∈ h.2, t ≤ 2) := by
  obtain ⟨l, r, z, j⟩ := stats e
  refine ⟨dec_code e, ?_, r, z, j, code_tags e⟩
  show (kidsT e).length + 1 = dA e + 2 * dB e + 1
  omega

/-- the cost inequality is monotone: it survives lowering (a, b) -/
theorem cost_mono2 (v k A B u w : ℕ)
    (h : v * 4 ^ (A + u) * 3 ^ (B + w) ≤ 2 ^ k * 3 ^ (A + u) * 2 ^ (B + w)) :
    v * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B := by
  have h1 : (v * 4 ^ A * 3 ^ B) * (4 ^ u * 3 ^ w) ≤ (2 ^ k * 3 ^ A * 2 ^ B) * (4 ^ u * 3 ^ w) :=
    calc (v * 4 ^ A * 3 ^ B) * (4 ^ u * 3 ^ w) = v * 4 ^ (A + u) * 3 ^ (B + w) := by ring
      _ ≤ 2 ^ k * 3 ^ (A + u) * 2 ^ (B + w) := h
      _ = (2 ^ k * 3 ^ A * 2 ^ B) * (3 ^ u * 2 ^ w) := by ring
      _ ≤ (2 ^ k * 3 ^ A * 2 ^ B) * (4 ^ u * 3 ^ w) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) u)
          (Nat.pow_le_pow_left (by norm_num) w))
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

/-- **Lemma A_C + B_C (code form), hypothesis-free.** Every Campbell formula e has a record code R with
    parameters (A, B) that decodes exactly to val e, has A + 2B + 1 records, A + B tags of which B are zero,
    all tags ≤ 2, exponent sum ≤ leaves − A, and satisfies the two-rate cost inequality at (A, B). -/
theorem val_code_any (e : MExpr) :
    ∃ R : List (ℕ × List ℕ), ∃ A B : ℕ,
      decR R = val e ∧ R.length = A + 2 * B + 1 ∧ rsum R = A + B ∧ zsum R = B ∧
      jsum R + A ≤ e.leaves ∧ (∀ h ∈ R, ∀ t ∈ h.2, t ≤ 2) ∧
      val e * 4 ^ A * 3 ^ B ≤ 2 ^ e.leaves * 3 ^ A * 2 ^ B := by
  obtain ⟨d, l, r, z, j, tg⟩ := code_spec (nf2 e)
  obtain ⟨hA, hB⟩ := dAB_le (nf2 e)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hB
  have hc := val_cost2_any e
  rw [hu, hw] at hc
  refine ⟨codeR (nf2 e), dA (nf2 e), dB (nf2 e), ?_, l, r, z, ?_, tg, cost_mono2 _ _ _ _ u w hc⟩
  · rw [d, nf2_val]
  · exact le_trans j (nf2_leaves e)

end MB

/-! ## Part MK (task 287): Lemma B_C, COUNT form. Exp 114: `MK.card_le_sum` DIAGNOSTIC PASSED
(standard axioms only). Exploratory: no independent review yet.

Everything above this line is the exp-113 version (MB.val_code_any DIAGNOSTIC PASSED).
Route: a record list R splits as (jl R, rl R, tcat R) = (exponents, tag counts, concatenated tags);
`rjoin` inverts the split (`join_split`), so every decoded value lies in the image of a product Finset
  vecs K F ×ˢ vecs m F ×ˢ tz A B,   F = A + 2B + 1, m = A + B, K = k − A,
whose card is ≤ f K F · f m F · g A B, with f k L = C(k+L, L) (B1) and g A B = 2^A · C(A+B, A).
Weighted kernels (`f_wbound`, `g_wbound`) replace the binomial-entropy step C(N,r) ≤ p^{-r}(1-p)^{-(N-r)}
by integer weights. -/

namespace MK

/-! ### length-L lists with sum ≤ k (verbatim B1 Part A, exp 99) -/

def f : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | k + 1, L + 1 => f (k + 1) L + f k (L + 1)

theorem f_succ_succ (k L : ℕ) : f (k + 1) (L + 1) = f (k + 1) L + f k (L + 1) := by
  simp only [f]

theorem f_zero_left (L : ℕ) : f 0 L = 1 := by
  cases L <;> simp only [f]

open Finset

/-- length-`L` lists over ℕ with sum at most `k` -/
def vecs : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | k, L + 1 => (range (k + 1)).biUnion (fun a => (vecs (k - a) L).image (fun l => a :: l))

theorem mem_vecs (L : ℕ) : ∀ (k : ℕ) (l : List ℕ), l ∈ vecs k L ↔ l.length = L ∧ l.sum ≤ k := by
  induction L with
  | zero =>
    intro k l
    cases l with
    | nil => simp [vecs]
    | cons _ _ => simp [vecs]
  | succ L ih =>
    intro k l
    cases l with
    | nil => simp [vecs]
    | cons b t =>
      simp only [vecs, mem_biUnion, mem_range, mem_image, List.cons.injEq, List.length_cons,
        List.sum_cons]
      constructor
      · rintro ⟨a, ha, t', ht', hab, htt⟩
        subst hab
        subst htt
        obtain ⟨h1, h2⟩ := (ih _ _).1 ht'
        exact ⟨by omega, by omega⟩
      · rintro ⟨hlen, hsum⟩
        refine ⟨b, by omega, t, ?_, rfl, rfl⟩
        exact (ih (k - b) t).2 ⟨by omega, by omega⟩

theorem hockey (k L : ℕ) : ∑ a ∈ range (k + 1), f (k - a) L = f k (L + 1) := by
  induction k with
  | zero => simp [f_zero_left]
  | succ k ih =>
    rw [sum_range_succ', f_succ_succ, ← ih]
    have hs : ∀ a : ℕ, k + 1 - (a + 1) = k - a := fun a => by omega
    simp only [hs, Nat.sub_zero]
    ring

theorem card_vecs_le : ∀ (L k : ℕ), (vecs k L).card ≤ f k L
  | 0, k => by simp [vecs, f]
  | L + 1, k => by
    calc (vecs k (L + 1)).card
        ≤ ∑ a ∈ range (k + 1), ((vecs (k - a) L).image (fun l => a :: l)).card := by
          simp only [vecs]
          exact card_biUnion_le
      _ ≤ ∑ a ∈ range (k + 1), f (k - a) L := by
          apply sum_le_sum
          intro a _
          exact card_image_le.trans (card_vecs_le L (k - a))
      _ = f k (L + 1) := hockey k L

/-- weighted stars-and-bars kernel: u^k v^L C(k+L, L) ≤ (u+v)^(k+L) (B1's f_bound is u = 16, v = 1) -/
theorem f_wbound (u v : ℕ) : ∀ k L : ℕ, u ^ k * v ^ L * f k L ≤ (u + v) ^ (k + L)
  | k, 0 => by
      simp only [f, pow_zero, mul_one, add_zero]
      exact Nat.pow_le_pow_left (Nat.le_add_right u v) k
  | 0, L + 1 => by
      simp only [f, pow_zero, one_mul, zero_add, mul_one]
      exact Nat.pow_le_pow_left (Nat.le_add_left v u) (L + 1)
  | k + 1, L + 1 => by
      have h1 := f_wbound u v (k + 1) L
      have h2 := f_wbound u v k (L + 1)
      rw [f_succ_succ]
      calc u ^ (k + 1) * v ^ (L + 1) * (f (k + 1) L + f k (L + 1))
          = v * (u ^ (k + 1) * v ^ L * f (k + 1) L) + u * (u ^ k * v ^ (L + 1) * f k (L + 1)) := by ring
        _ ≤ v * (u + v) ^ (k + 1 + L) + u * (u + v) ^ (k + (L + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul le_rfl h1) (Nat.mul_le_mul le_rfl h2)
        _ = (u + v) ^ (k + 1 + (L + 1)) := by ring

/-! ### tag strings: A nonzero tags in {1,2}, B zero tags -/

/-- g A B = 2^A · C(A+B, A) -/
def g : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | A + 1, 0 => 2 * g A 0
  | 0, B + 1 => g 0 B
  | A + 1, B + 1 => g (A + 1) B + 2 * g A (B + 1)

/-- weighted tag kernel: p^A q^B · 2^A C(A+B, A) ≤ (2p+q)^(A+B) -/
theorem g_wbound (p q : ℕ) : ∀ A B : ℕ, p ^ A * q ^ B * g A B ≤ (2 * p + q) ^ (A + B)
  | 0, 0 => by simp [g]
  | A + 1, 0 => by
      have h := g_wbound p q A 0
      calc p ^ (A + 1) * q ^ 0 * g (A + 1) 0 = (2 * p) * (p ^ A * q ^ 0 * g A 0) := by
            simp only [g]
            ring
        _ ≤ (2 * p + q) * (2 * p + q) ^ (A + 0) := Nat.mul_le_mul (Nat.le_add_right _ _) h
        _ = (2 * p + q) ^ (A + 1 + 0) := by ring
  | 0, B + 1 => by
      have h := g_wbound p q 0 B
      calc p ^ 0 * q ^ (B + 1) * g 0 (B + 1) = q * (p ^ 0 * q ^ B * g 0 B) := by
            simp only [g]
            ring
        _ ≤ (2 * p + q) * (2 * p + q) ^ (0 + B) := Nat.mul_le_mul (Nat.le_add_left _ _) h
        _ = (2 * p + q) ^ (0 + (B + 1)) := by ring
  | A + 1, B + 1 => by
      have h1 := g_wbound p q (A + 1) B
      have h2 := g_wbound p q A (B + 1)
      calc p ^ (A + 1) * q ^ (B + 1) * g (A + 1) (B + 1)
          = q * (p ^ (A + 1) * q ^ B * g (A + 1) B) + 2 * p * (p ^ A * q ^ (B + 1) * g A (B + 1)) := by
            simp only [g]
            ring
        _ ≤ q * (2 * p + q) ^ (A + 1 + B) + 2 * p * (2 * p + q) ^ (A + (B + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul le_rfl h1) (Nat.mul_le_mul le_rfl h2)
        _ = (2 * p + q) ^ (A + 1 + (B + 1)) := by ring

/-- tag strings with A tags in {1,2} and B zero tags (recursive Finset) -/
def tz : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | A + 1, 0 => (tz A 0).image (fun l => 1 :: l) ∪ (tz A 0).image (fun l => 2 :: l)
  | 0, B + 1 => (tz 0 B).image (fun l => 0 :: l)
  | A + 1, B + 1 => (tz (A + 1) B).image (fun l => 0 :: l) ∪
      ((tz A (B + 1)).image (fun l => 1 :: l) ∪ (tz A (B + 1)).image (fun l => 2 :: l))

theorem card_tz : ∀ A B : ℕ, (tz A B).card ≤ g A B
  | 0, 0 => by simp [tz, g]
  | A + 1, 0 => by
      have h := card_tz A 0
      have e1 : tz (A + 1) 0 = (tz A 0).image (fun l => 1 :: l) ∪ (tz A 0).image (fun l => 2 :: l) := by
        simp only [tz]
      have e2 : g (A + 1) 0 = 2 * g A 0 := by simp only [g]
      rw [e1, e2]
      calc _ ≤ ((tz A 0).image (fun l => 1 :: l)).card + ((tz A 0).image (fun l => 2 :: l)).card :=
            card_union_le _ _
        _ ≤ g A 0 + g A 0 := Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)
        _ = 2 * g A 0 := by ring
  | 0, B + 1 => by
      have h := card_tz 0 B
      have e1 : tz 0 (B + 1) = (tz 0 B).image (fun l => 0 :: l) := by simp only [tz]
      have e2 : g 0 (B + 1) = g 0 B := by simp only [g]
      rw [e1, e2]
      exact card_image_le.trans h
  | A + 1, B + 1 => by
      have h1 := card_tz (A + 1) B
      have h2 := card_tz A (B + 1)
      have e1 : tz (A + 1) (B + 1) = (tz (A + 1) B).image (fun l => 0 :: l) ∪
          ((tz A (B + 1)).image (fun l => 1 :: l) ∪ (tz A (B + 1)).image (fun l => 2 :: l)) := by
        simp only [tz]
      have e2 : g (A + 1) (B + 1) = g (A + 1) B + 2 * g A (B + 1) := by simp only [g]
      rw [e1, e2]
      calc _ ≤ ((tz (A + 1) B).image (fun l => 0 :: l)).card +
            ((tz A (B + 1)).image (fun l => 1 :: l) ∪ (tz A (B + 1)).image (fun l => 2 :: l)).card :=
            card_union_le _ _
        _ ≤ g (A + 1) B + (g A (B + 1) + g A (B + 1)) :=
            Nat.add_le_add (card_image_le.trans h1)
              ((card_union_le _ _).trans
                (Nat.add_le_add (card_image_le.trans h2) (card_image_le.trans h2)))
        _ = g (A + 1) B + 2 * g A (B + 1) := by ring

theorem zc_le_length : ∀ l : List ℕ, MB.zc l ≤ l.length
  | [] => le_refl 0
  | 0 :: l => by
      have := zc_le_length l
      show MB.zc l + 1 ≤ l.length + 1
      omega
  | (_ + 1) :: l => by
      have := zc_le_length l
      show MB.zc l ≤ l.length + 1
      omega

/-- membership (only the direction needed for counting) -/
theorem mem_tz : ∀ (l : List ℕ) (A B : ℕ), l.length = A + B → MB.zc l = B →
    (∀ t ∈ l, t ≤ 2) → l ∈ tz A B
  | [], A, B, hl, _, _ => by
      have h0 : 0 = A + B := hl
      obtain ⟨rfl, rfl⟩ : A = 0 ∧ B = 0 := ⟨by omega, by omega⟩
      have e : tz 0 0 = {[]} := by simp only [tz]
      rw [e]
      exact mem_singleton_self _
  | 0 :: l, A, B, hl, hz, ht => by
      have hl' : l.length + 1 = A + B := hl
      have hz' : MB.zc l + 1 = B := hz
      have ht' : ∀ s ∈ l, s ≤ 2 := fun s h => ht s (List.mem_cons.mpr (Or.inr h))
      obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      have ih := mem_tz l A B' (by omega) (by omega) ht'
      cases A with
      | zero =>
        have e : tz 0 (B' + 1) = (tz 0 B').image (fun l => 0 :: l) := by simp only [tz]
        rw [e]
        exact mem_image_of_mem _ ih
      | succ A =>
        have e : tz (A + 1) (B' + 1) = (tz (A + 1) B').image (fun l => 0 :: l) ∪
            ((tz A (B' + 1)).image (fun l => 1 :: l) ∪ (tz A (B' + 1)).image (fun l => 2 :: l)) := by
          simp only [tz]
        rw [e]
        exact mem_union_left _ (mem_image_of_mem _ ih)
  | (t + 1) :: l, A, B, hl, hz, ht => by
      have hl' : l.length + 1 = A + B := hl
      have hz' : MB.zc l = B := hz
      have ht' : ∀ s ∈ l, s ≤ 2 := fun s h => ht s (List.mem_cons.mpr (Or.inr h))
      have h2 : t + 1 ≤ 2 := ht (t + 1) (List.mem_cons.mpr (Or.inl rfl))
      have hzl := zc_le_length l
      obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      have ih := mem_tz l A' B (by omega) hz' ht'
      have hmem : (t + 1) :: l ∈ (tz A' B).image (fun l => 1 :: l) ∪ (tz A' B).image (fun l => 2 :: l) := by
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ ih)
        · exact mem_union_right _ (mem_image_of_mem _ ih)
      cases B with
      | zero =>
        have e : tz (A' + 1) 0 = (tz A' 0).image (fun l => 1 :: l) ∪ (tz A' 0).image (fun l => 2 :: l) := by
          simp only [tz]
        rw [e]
        exact hmem
      | succ B =>
        have e : tz (A' + 1) (B + 1) = (tz (A' + 1) B).image (fun l => 0 :: l) ∪
            ((tz A' (B + 1)).image (fun l => 1 :: l) ∪ (tz A' (B + 1)).image (fun l => 2 :: l)) := by
          simp only [tz]
        rw [e]
        exact mem_union_right _ hmem

/-! ### splitting a record list into (exponents, tag counts, concatenated tags) -/

def jl : List (ℕ × List ℕ) → List ℕ
  | [] => []
  | h :: R => h.1 :: jl R

def rl : List (ℕ × List ℕ) → List ℕ
  | [] => []
  | h :: R => h.2.length :: rl R

def tcat : List (ℕ × List ℕ) → List ℕ
  | [] => []
  | h :: R => h.2 ++ tcat R

def rjoin : List ℕ → List ℕ → List ℕ → List (ℕ × List ℕ)
  | j :: js, r :: rs, ts => (j, ts.take r) :: rjoin js rs (ts.drop r)
  | _, _, _ => []

theorem join_split : ∀ R : List (ℕ × List ℕ), rjoin (jl R) (rl R) (tcat R) = R
  | [] => rfl
  | h :: R => by
      have ih := join_split R
      show (h.1, (h.2 ++ tcat R).take h.2.length) ::
          rjoin (jl R) (rl R) ((h.2 ++ tcat R).drop h.2.length) = h :: R
      simp [ih]

theorem jl_len : ∀ R : List (ℕ × List ℕ), (jl R).length = R.length
  | [] => rfl
  | _ :: R => by
      show (jl R).length + 1 = R.length + 1
      rw [jl_len R]

theorem rl_len : ∀ R : List (ℕ × List ℕ), (rl R).length = R.length
  | [] => rfl
  | _ :: R => by
      show (rl R).length + 1 = R.length + 1
      rw [rl_len R]

theorem jl_sum : ∀ R : List (ℕ × List ℕ), (jl R).sum = MB.jsum R
  | [] => by simp [jl, MB.jsum]
  | h :: R => by
      show (h.1 :: jl R).sum = h.1 + MB.jsum R
      rw [List.sum_cons, jl_sum R]

theorem rl_sum : ∀ R : List (ℕ × List ℕ), (rl R).sum = MB.rsum R
  | [] => by simp [rl, MB.rsum]
  | h :: R => by
      show (h.2.length :: rl R).sum = h.2.length + MB.rsum R
      rw [List.sum_cons, rl_sum R]

theorem tcat_len : ∀ R : List (ℕ × List ℕ), (tcat R).length = MB.rsum R
  | [] => rfl
  | h :: R => by
      show (h.2 ++ tcat R).length = h.2.length + MB.rsum R
      rw [List.length_append, tcat_len R]

theorem tcat_zc : ∀ R : List (ℕ × List ℕ), MB.zc (tcat R) = MB.zsum R
  | [] => rfl
  | h :: R => by
      show MB.zc (h.2 ++ tcat R) = MB.zc h.2 + MB.zsum R
      rw [MB.zc_append, tcat_zc R]

theorem tcat_tags : ∀ R : List (ℕ × List ℕ), (∀ h ∈ R, ∀ t ∈ h.2, t ≤ 2) → ∀ t ∈ tcat R, t ≤ 2
  | [], _ => by
      intro t ht
      have h' : t ∈ ([] : List ℕ) := ht
      simp at h'
  | h :: R, hR => by
      intro t ht
      have ht' : t ∈ h.2 ++ tcat R := ht
      rcases List.mem_append.mp ht' with h1 | h1
      · exact hR h (List.mem_cons.mpr (Or.inl rfl)) t h1
      · exact tcat_tags R (fun h' hh' => hR h' (List.mem_cons.mpr (Or.inr hh'))) t h1

/-! ### the counting Finset -/

/-- all values decoded from record codes with parameters (A, B) and exponent budget K -/
def bcVals (K A B : ℕ) : Finset ℕ :=
  ((vecs K (A + 2 * B + 1) ×ˢ vecs (A + B) (A + 2 * B + 1)) ×ˢ tz A B).image
    (fun p : (List ℕ × List ℕ) × List ℕ => MB.decR (rjoin p.1.1 p.1.2 p.2))

theorem mem_bcVals (R : List (ℕ × List ℕ)) (K A B : ℕ)
    (hl : R.length = A + 2 * B + 1) (hr : MB.rsum R = A + B) (hz : MB.zsum R = B)
    (hj : MB.jsum R ≤ K) (ht : ∀ h ∈ R, ∀ t ∈ h.2, t ≤ 2) :
    MB.decR R ∈ bcVals K A B := by
  have h1 : jl R ∈ vecs K (A + 2 * B + 1) :=
    (mem_vecs _ _ _).2 ⟨(jl_len R).trans hl, le_of_eq_of_le (jl_sum R) hj⟩
  have h2 : rl R ∈ vecs (A + B) (A + 2 * B + 1) :=
    (mem_vecs _ _ _).2 ⟨(rl_len R).trans hl, le_of_eq ((rl_sum R).trans hr)⟩
  have h3 : tcat R ∈ tz A B :=
    mem_tz (tcat R) A B ((tcat_len R).trans hr) ((tcat_zc R).trans hz) (tcat_tags R ht)
  have hm : ((jl R, rl R), tcat R) ∈
      (vecs K (A + 2 * B + 1) ×ˢ vecs (A + B) (A + 2 * B + 1)) ×ˢ tz A B :=
    mem_product.2 ⟨mem_product.2 ⟨h1, h2⟩, h3⟩
  have hv : MB.decR (rjoin (jl R) (rl R) (tcat R)) ∈ bcVals K A B := by
    unfold bcVals
    exact mem_image_of_mem
      (fun p : (List ℕ × List ℕ) × List ℕ => MB.decR (rjoin p.1.1 p.1.2 p.2)) hm
  rwa [join_split] at hv

theorem card_bcVals (K A B : ℕ) :
    (bcVals K A B).card ≤ f K (A + 2 * B + 1) * f (A + B) (A + 2 * B + 1) * g A B := by
  unfold bcVals
  calc _ ≤ ((vecs K (A + 2 * B + 1) ×ˢ vecs (A + B) (A + 2 * B + 1)) ×ˢ tz A B).card := card_image_le
    _ = (vecs K (A + 2 * B + 1)).card * (vecs (A + B) (A + 2 * B + 1)).card * (tz A B).card := by
        rw [card_product, card_product]
    _ ≤ f K (A + 2 * B + 1) * f (A + B) (A + 2 * B + 1) * g A B :=
        Nat.mul_le_mul (Nat.mul_le_mul (card_vecs_le _ _) (card_vecs_le _ _)) (card_tz A B)

/-- integer-weighted form of the count (all three binomial-entropy steps at once) -/
theorem card_bcVals_weighted (K A B u v u' v' p q : ℕ) :
    (u ^ K * v ^ (A + 2 * B + 1)) * (u' ^ (A + B) * v' ^ (A + 2 * B + 1)) * (p ^ A * q ^ B) *
        (bcVals K A B).card
      ≤ (u + v) ^ (K + (A + 2 * B + 1)) * (u' + v') ^ (A + B + (A + 2 * B + 1)) *
        (2 * p + q) ^ (A + B) := by
  have h := card_bcVals K A B
  calc _ ≤ (u ^ K * v ^ (A + 2 * B + 1)) * (u' ^ (A + B) * v' ^ (A + 2 * B + 1)) * (p ^ A * q ^ B) *
          (f K (A + 2 * B + 1) * f (A + B) (A + 2 * B + 1) * g A B) := Nat.mul_le_mul le_rfl h
    _ = (u ^ K * v ^ (A + 2 * B + 1) * f K (A + 2 * B + 1)) *
          (u' ^ (A + B) * v' ^ (A + 2 * B + 1) * f (A + B) (A + 2 * B + 1)) *
          (p ^ A * q ^ B * g A B) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (f_wbound u v _ _) (f_wbound u' v' _ _)) (g_wbound p q A B)

/-! ### Lemma B_C (count form) for every Campbell formula -/

theorem val_mem_bcVals (e : MC.MExpr) (k : ℕ) (hk : e.leaves ≤ k) :
    ∃ A B : ℕ, A ≤ k ∧ MC.val e ∈ bcVals (k - A) A B ∧
      MC.val e * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B := by
  obtain ⟨R, A, B, hd, hl, hr, hz, hj, ht, hc⟩ := MB.val_code_any e
  refine ⟨A, B, by omega, ?_, ?_⟩
  · rw [← hd]
    exact mem_bcVals R (k - A) A B hl hr hz (by omega) ht
  · exact le_trans hc
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) le_rfl) le_rfl)

/-- **Lemma B_C, count form.** If every n ∈ s is the value of a Campbell formula with ≤ k leaves, and
    the cost inequality at (A, B) forces B < M, then |s| ≤ Σ_{A ≤ k} Σ_{B < M} |bcVals (k−A) A B|. -/
theorem card_le_sum (k M : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ k ∧
      ∀ A B : ℕ, MC.val e * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B → B < M) :
    s.card ≤ ∑ A ∈ range (k + 1), ∑ B ∈ range M, (bcVals (k - A) A B).card := by
  have hsub : s ⊆ (range (k + 1)).biUnion
      (fun A => (range M).biUnion (fun B => bcVals (k - A) A B)) := by
    intro n hn
    obtain ⟨e, hv, hk, hB⟩ := hs n hn
    obtain ⟨A, B, hA, hmem, hc⟩ := val_mem_bcVals e k hk
    rw [← hv]
    exact mem_biUnion.2 ⟨A, mem_range.2 (by omega), mem_biUnion.2 ⟨B, mem_range.2 (hB A B hc), hmem⟩⟩
  calc s.card ≤ _ := card_le_card hsub
    _ ≤ ∑ A ∈ range (k + 1), ((range M).biUnion (fun B => bcVals (k - A) A B)).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun A _ => card_biUnion_le)

end MK

/-! ## Part MK47 (NEW, task 288): the δ = 47/1000 density instance. EXPLORATORY DRAFT, NOT YET COMPILED.
Everything above this line is the exp-114 version.
Weights in `card_bcVals_weighted`: (u,v) = (7,1), (u',v') = (2,3), (p,q) = (1,2).
Integer certificates (prime bases): 2^14 ≤ 7^5, 3^79·5^10 ≤ 2^149, 2^114·5^15 ≤ 3^94.
Per feasible pair (A,B) (some n > 2^N/2 with cost at (A,B) and budget k):
    |bcVals (k−A) A B|^5 · 3^5 · 2^(84N) ≤ 2^(85k+99) · 5^5.
With k = N + j, 1000 j ≤ 47 N:  85k − 84N = N + 85j ≤ 4.995 N, hence θ = 999/1000. -/

namespace MK

open Finset

set_option exponentiation.threshold 1000 in
theorem cert47 :
    (2:ℕ) ^ 14 ≤ 7 ^ 5 ∧ (3:ℕ) ^ 79 * 5 ^ 10 ≤ 2 ^ 149 ∧ (2:ℕ) ^ 114 * 5 ^ 15 ≤ 3 ^ 94 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/- the per-pair arithmetic: weighted count + cost^84 + certificates, cancelled by a common factor
   (task 289: plain comment; a doc comment may not precede `set_option ... in`, exp 115 parse error) -/
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 1000 in
theorem core47 (c K A B N : ℕ)
    (h1 : (7 ^ K * 1 ^ (A + 2 * B + 1)) * (2 ^ (A + B) * 3 ^ (A + 2 * B + 1)) * (1 ^ A * 2 ^ B) * c
      ≤ (7 + 1) ^ (K + (A + 2 * B + 1)) * (2 + 3) ^ (A + B + (A + 2 * B + 1)) * (2 * 1 + 2) ^ (A + B))
    (h2 : 2 ^ N * 4 ^ A * 3 ^ B ≤ 2 ^ (K + A + 1) * 3 ^ A * 2 ^ B) :
    c ^ 5 * 3 ^ 5 * 2 ^ (84 * N) ≤ 2 ^ (85 * K + 85 * A + 99) * 5 ^ 5 := by
  obtain ⟨cK, cA, cB⟩ := cert47
  have e1 : ((7:ℕ) + 1) ^ (K + (A + 2 * B + 1)) = 2 ^ (3 * (K + (A + 2 * B + 1))) := by
    rw [pow_mul]; norm_num
  have e2 : ((2:ℕ) + 3) ^ (A + B + (A + 2 * B + 1)) = 5 ^ (A + B + (A + 2 * B + 1)) := by
    norm_num
  have e3 : ((2:ℕ) * 1 + 2) ^ (A + B) = 2 ^ (2 * (A + B)) := by
    rw [pow_mul]; norm_num
  have e4 : (4:ℕ) ^ A = 2 ^ (2 * A) := by
    rw [pow_mul]; norm_num
  rw [e1, e2, e3] at h1
  rw [e4] at h2
  have p1 := Nat.pow_le_pow_left h1 5
  have p2 := Nat.pow_le_pow_left h2 84
  have hK : (2:ℕ) ^ (14 * K) ≤ 7 ^ (5 * K) := by
    have h := Nat.pow_le_pow_left cK K
    rwa [← pow_mul, ← pow_mul] at h
  have hA : (3:ℕ) ^ (79 * A) * 5 ^ (10 * A) ≤ 2 ^ (149 * A) := by
    have h := Nat.pow_le_pow_left cA A
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hB : (2:ℕ) ^ (114 * B) * 5 ^ (15 * B) ≤ 3 ^ (94 * B) := by
    have h := Nat.pow_le_pow_left cB B
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p1 p2) hK) hA) hB
  have hZ : 0 < (2:ℕ) ^ (14 * K + 173 * A + 124 * B) * 3 ^ (84 * A + 94 * B) *
      5 ^ (10 * A + 15 * B) * 7 ^ (5 * K) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hZ
  exact le_trans (le_of_eq (by ring)) (le_trans hm (le_of_eq (by ring)))

theorem pair_bound47 (N k A B : ℕ) (hA : A ≤ k)
    (hfeas : 2 ^ N * 4 ^ A * 3 ^ B ≤ 2 ^ (k + 1) * 3 ^ A * 2 ^ B) :
    (bcVals (k - A) A B).card ^ 5 * 3 ^ 5 * 2 ^ (84 * N) ≤ 2 ^ (85 * k + 99) * 5 ^ 5 := by
  have hk : k - A + A = k := Nat.sub_add_cancel hA
  have h2 : 2 ^ N * 4 ^ A * 3 ^ B ≤ 2 ^ (k - A + A + 1) * 3 ^ A * 2 ^ B := by
    rw [hk]; exact hfeas
  have h := core47 (bcVals (k - A) A B).card (k - A) A B N
    (card_bcVals_weighted (k - A) A B 7 1 2 3 1 2) h2
  rwa [show 85 * (k - A) + 85 * A + 99 = 85 * k + 99 by omega] at h

/-- filtered count: only pairs (A,B) realised by some n ∈ s with its cost inequality contribute -/
theorem card_le_sumF (k M : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ k ∧
      ∀ A B : ℕ, MC.val e * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B → B < M) :
    s.card ≤ ∑ A ∈ range (k + 1), ∑ B ∈ range M,
      ((bcVals (k - A) A B).filter
        (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B)).card := by
  have hsub : s ⊆ (range (k + 1)).biUnion (fun A => (range M).biUnion (fun B =>
      (bcVals (k - A) A B).filter
        (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B))) := by
    intro n hn
    obtain ⟨e, hv, hk, hB⟩ := hs n hn
    obtain ⟨A, B, hA, hmem, hc⟩ := val_mem_bcVals e k hk
    have hc' : n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B := hv ▸ hc
    have hmem' : n ∈ bcVals (k - A) A B := hv ▸ hmem
    exact mem_biUnion.2 ⟨A, mem_range.2 (by omega),
      mem_biUnion.2 ⟨B, mem_range.2 (hB A B hc), mem_filter.2 ⟨hmem', hn, hc'⟩⟩⟩
  calc s.card ≤ _ := card_le_card hsub
    _ ≤ ∑ A ∈ range (k + 1), ((range M).biUnion (fun B => (bcVals (k - A) A B).filter
        (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B))).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun A _ => card_biUnion_le)

theorem filt_bound47 (N k A B : ℕ) (hA : A ≤ k) (s : Finset ℕ) (hbig : ∀ n ∈ s, 2 ^ N < 2 * n) :
    ((bcVals (k - A) A B).filter
        (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B)).card ^ 5 * 3 ^ 5 * 2 ^ (84 * N)
      ≤ 2 ^ (85 * k + 99) * 5 ^ 5 := by
  rcases Finset.eq_empty_or_nonempty ((bcVals (k - A) A B).filter
      (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B)) with h | ⟨n, hn⟩
  · rw [h, Finset.card_empty]
    simp
  · obtain ⟨_, hns, hc⟩ := Finset.mem_filter.1 hn
    have hb := hbig n hns
    have hfeas : 2 ^ N * 4 ^ A * 3 ^ B ≤ 2 ^ (k + 1) * 3 ^ A * 2 ^ B :=
      calc 2 ^ N * 4 ^ A * 3 ^ B ≤ 2 * n * 4 ^ A * 3 ^ B :=
            Nat.mul_le_mul (Nat.mul_le_mul hb.le le_rfl) le_rfl
        _ = 2 * (n * 4 ^ A * 3 ^ B) := by ring
        _ ≤ 2 * (2 ^ k * 3 ^ A * 2 ^ B) := Nat.mul_le_mul le_rfl hc
        _ = 2 ^ (k + 1) * 3 ^ A * 2 ^ B := by ring
    have hcard := Finset.card_filter_le (bcVals (k - A) A B)
      (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ k * 3 ^ A * 2 ^ B)
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hcard 5) le_rfl) le_rfl)
      (pair_bound47 N k A B hA hfeas)

theorem pow_gap (j B : ℕ) (h : 2 * j + 2 ≤ B) : 2 ^ (j + 1 + B) ≤ 3 ^ B := by
  obtain ⟨r, rfl⟩ : ∃ r, B = 2 * j + 2 + r := ⟨B - (2 * j + 2), by omega⟩
  have h8 : (2 ^ (j + 1)) ^ 3 ≤ (3 ^ (j + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm (j + 1) 3, mul_comm (j + 1) 2, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hr : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num) r
  calc 2 ^ (j + 1 + (2 * j + 2 + r)) = (2 ^ (j + 1)) ^ 3 * 2 ^ r := by ring
    _ ≤ (3 ^ (j + 1)) ^ 2 * 3 ^ r := Nat.mul_le_mul h8 hr
    _ = 3 ^ (2 * j + 2 + r) := by ring

/-- the cost inequality with budget N + j and n > 2^N/2 forces B < 2j + 2 -/
theorem B_lt47 (N j n A B : ℕ) (hn : 2 ^ N < 2 * n)
    (hc : n * 4 ^ A * 3 ^ B ≤ 2 ^ (N + j) * 3 ^ A * 2 ^ B) : B < 2 * j + 2 := by
  by_contra hB
  have h3 := pow_gap j B (by omega)
  have h34 : (3:ℕ) ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
  have h1 : n * 3 ^ B * 4 ^ A ≤ 2 ^ (N + j) * 2 ^ B * 4 ^ A :=
    calc n * 3 ^ B * 4 ^ A = n * 4 ^ A * 3 ^ B := by ring
      _ ≤ 2 ^ (N + j) * 3 ^ A * 2 ^ B := hc
      _ ≤ 2 ^ (N + j) * 4 ^ A * 2 ^ B := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) le_rfl
      _ = 2 ^ (N + j) * 2 ^ B * 4 ^ A := by ring
  have h2 : n * 3 ^ B ≤ 2 ^ (N + j) * 2 ^ B := Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : 2 ^ N * 3 ^ B < 2 * n * 3 ^ B := mul_lt_mul_of_pos_right hn (by positivity)
  exact absurd (calc 2 ^ N * 3 ^ B < 2 * n * 3 ^ B := h4
      _ = 2 * (n * 3 ^ B) := by ring
      _ ≤ 2 * (2 ^ (N + j) * 2 ^ B) := Nat.mul_le_mul le_rfl h2
      _ = 2 ^ N * 2 ^ (j + 1 + B) := by ring
      _ ≤ 2 ^ N * 3 ^ B := Nat.mul_le_mul le_rfl h3) (lt_irrefl _)

set_option exponentiation.threshold 1000 in
/-- fifth-root step: each filtered count is ≤ 2^d once 5d ≥ N + 85j + 103
    (task 290: `le_of_not_lt` is absent in the pinned Mathlib, exp 116; use core `Nat.not_lt`) -/
theorem filt_le47 (N j d A B : ℕ) (hA : A ≤ N + j) (hd : N + 85 * j + 103 ≤ 5 * d)
    (s : Finset ℕ) (hbig : ∀ n ∈ s, 2 ^ N < 2 * n) :
    ((bcVals (N + j - A) A B).filter
        (fun n => n ∈ s ∧ n * 4 ^ A * 3 ^ B ≤ 2 ^ (N + j) * 3 ^ A * 2 ^ B)).card ≤ 2 ^ d := by
  refine Nat.not_lt.mp (fun h => ?_)
  have hb := filt_bound47 N (N + j) A B hA s hbig
  have h5 := Nat.pow_le_pow_left h.le 5
  have hc5 := le_trans (Nat.mul_le_mul (Nat.mul_le_mul h5 le_rfl) le_rfl) hb
  have hpow : (2:ℕ) ^ (85 * (N + j) + 103) ≤ 2 ^ (5 * d) * 2 ^ (84 * N) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlow : 2 ^ (85 * (N + j) + 99) * 3888 ≤ (2 ^ d) ^ 5 * 3 ^ 5 * 2 ^ (84 * N) :=
    calc 2 ^ (85 * (N + j) + 99) * 3888 = 2 ^ (85 * (N + j) + 103) * 243 := by ring
      _ ≤ 2 ^ (5 * d) * 2 ^ (84 * N) * 243 := Nat.mul_le_mul hpow le_rfl
      _ = (2 ^ d) ^ 5 * 3 ^ 5 * 2 ^ (84 * N) := by ring
  have hpos : 0 < (2:ℕ) ^ (85 * (N + j) + 99) := by positivity
  have hfin := Nat.le_of_mul_le_mul_left (hlow.trans hc5) hpos
  norm_num at hfin

/-- **block count, δ = 47/1000 form.** Budget N + j, block n > 2^N/2. -/
theorem block47 (N j d : ℕ) (hd : N + 85 * j + 103 ≤ 5 * d) (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ N + j)
    (hbig : ∀ n ∈ s, 2 ^ N < 2 * n) :
    s.card ≤ (N + j + 1) * (2 * j + 2) * 2 ^ d := by
  have hsum := card_le_sumF (N + j) (2 * j + 2) s (fun n hn => by
    obtain ⟨e, he, hl⟩ := hs n hn
    refine ⟨e, he, hl, fun A B hc => B_lt47 N j (MC.val e) A B ?_ hc⟩
    rw [he]; exact hbig n hn)
  calc s.card ≤ _ := hsum
    _ ≤ ∑ A ∈ range (N + j + 1), ∑ B ∈ range (2 * j + 2), 2 ^ d := by
        apply sum_le_sum
        intro A hA
        apply sum_le_sum
        intro B _
        exact filt_le47 N j d A B (by have := mem_range.1 hA; omega) hd s hbig
    _ = (N + j + 1) * (2 * j + 2) * 2 ^ d := by
        simp only [sum_const, card_range, smul_eq_mul]
        ring

/-- the dyadic-block bound used below: F47 N ≈ N² · 2^(0.999 N + 21.4) -/
def F47 (N : ℕ) : ℕ :=
  (N + 47 * N / 1000 + 1) * (2 * (47 * N / 1000) + 2) * 2 ^ ((N + 85 * (47 * N / 1000) + 107) / 5)

theorem F47_mono (N : ℕ) : F47 N ≤ F47 (N + 1) := by
  unfold F47
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- every dyadic block (2^N/2, 2^N] -/
theorem block_uniform47 (N : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, n ≤ 2 ^ N → P n → ∃ e : MC.MExpr, MC.val e = n ∧ 1000 * e.leaves ≤ 1047 * N) :
    ((Finset.Ioc (2 ^ N / 2) (2 ^ N)).filter P).card ≤ F47 N := by
  unfold F47
  refine block47 N (47 * N / 1000) ((N + 85 * (47 * N / 1000) + 107) / 5) (by omega) _ ?_ ?_
  · intro n hn
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.1 hn
    obtain ⟨e, he, hl⟩ := hP n (Finset.mem_Ioc.1 hmem).2 hp
    exact ⟨e, he, by omega⟩
  · intro n hn
    have h1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
    omega

/-- general log-free form with symbolic exponents (task 289: avoids the literal-exponent
    threshold error of exp 115): 2^(bL) ≤ n^a and n ≤ 2^j give bL ≤ aj -/
theorem leaves_of_pow_gen (j n L a b : ℕ) (hn : n ≤ 2 ^ j) (h : 2 ^ (b * L) ≤ n ^ a) :
    b * L ≤ a * j := by
  refine Nat.not_lt.mp (fun hc => ?_)
  have h1 : (2 : ℕ) ^ (a * j + 1) ≤ 2 ^ (b * L) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : n ^ a ≤ (2 ^ j) ^ a := Nat.pow_le_pow_left hn a
  have h3 : ((2 : ℕ) ^ j) ^ a = 2 ^ (a * j) := by
    rw [← pow_mul, Nat.mul_comm j a]
  have h4 : (2 : ℕ) ^ (a * j + 1) = 2 ^ (a * j) * 2 := pow_succ 2 (a * j)
  have hpos : 0 < (2 : ℕ) ^ (a * j) := by positivity
  have hch : (2 : ℕ) ^ (a * j) * 2 ≤ 2 ^ (a * j) := by
    rw [← h4]; exact h1.trans (h.trans (h2.trans h3.le))
  omega

set_option exponentiation.threshold 2000 in
/-- log-free form: 2^(1000L) ≤ n^1047 and n ≤ 2^j give 1000L ≤ 1047j -/
theorem leaves_of_pow47 (j n L : ℕ) (hn : n ≤ 2 ^ j) (h : 2 ^ (1000 * L) ≤ n ^ 1047) :
    1000 * L ≤ 1047 * j :=
  leaves_of_pow_gen j n L 1047 1000 hn h

theorem lin_step47 (N A B : ℕ) (h : A ≤ B) : (N + 1) * A + B ≤ (N + 1 + 1) * B := by
  have h1 : (N + 1) * A ≤ (N + 1) * B := Nat.mul_le_mul le_rfl h
  calc (N + 1) * A + B ≤ (N + 1) * B + B := Nat.add_le_add_right h1 B
    _ = (N + 1 + 1) * B := by ring

/-- cumulative count over (0, 2^N] -/
theorem cumulative47 (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n → ∃ e : MC.MExpr, MC.val e = n ∧ 2 ^ (1000 * e.leaves) ≤ n ^ 1047) (N : ℕ) :
    ((Finset.Ioc 0 (2 ^ N)).filter P).card ≤ (N + 1) * F47 N := by
  induction N with
  | zero =>
    show ((Finset.Ioc 0 (2 ^ 0)).filter P).card ≤ (0 + 1) * F47 0
    have h1 : ((Finset.Ioc 0 (2 ^ 0)).filter P).card ≤ 1 := by
      calc _ ≤ (Finset.Ioc 0 (2 ^ 0)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    have h2 : 0 < (0 + 1) * F47 0 := by unfold F47; positivity
    omega
  | succ N ih =>
    show ((Finset.Ioc 0 (2 ^ (N + 1))).filter P).card ≤ (N + 1 + 1) * F47 (N + 1)
    have hdiv : 2 ^ (N + 1) / 2 = 2 ^ N := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    have hsplit : Finset.Ioc 0 (2 ^ (N + 1)) = Finset.Ioc 0 (2 ^ N) ∪ Finset.Ioc (2 ^ N) (2 ^ (N + 1)) :=
      (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))).symm
    have hb := block_uniform47 (N + 1) P (fun n hn hp => by
      obtain ⟨e, he, hl⟩ := hP n hp
      exact ⟨e, he, leaves_of_pow47 (N + 1) n e.leaves hn hl⟩)
    rw [hdiv] at hb
    rw [hsplit, Finset.filter_union]
    calc _ ≤ ((Finset.Ioc 0 (2 ^ N)).filter P).card
          + ((Finset.Ioc (2 ^ N) (2 ^ (N + 1))).filter P).card := Finset.card_union_le _ _
      _ ≤ (N + 1) * F47 N + F47 (N + 1) := Nat.add_le_add ih hb
      _ ≤ (N + 1 + 1) * F47 (N + 1) := lin_step47 _ _ _ (F47_mono N)

/- Main statement (task 288, δ = 47/1000).  For every N, among 1 ≤ n ≤ 2^N at most (N+1)·F47 N
   integers admit a Campbell formula with 2^(1000·leaves) ≤ n^1047, i.e. B(n) ≤ 1.047·log₂ n.
   F47 N ≤ (N+1)²·2^(0.999 N + 22), so the set has natural density zero (exponent 999/1000). -/
open Classical in
theorem uniform_density47 (N : ℕ) :
    ((Finset.Ioc 0 (2 ^ N)).filter
      (fun n => ∃ e : MC.MExpr, MC.val e = n ∧ 2 ^ (1000 * e.leaves) ≤ n ^ 1047)).card
      ≤ (N + 1) * F47 N :=
  cumulative47 _ (fun _ h => h) N

/-! ## Task 292: block corollary (EXPLORATORY DRAFT, uncompiled when written)
Lines above this header are the exp-117 (task 290) diagnostic-passed version, unchanged.

Neutral statement (no attribution): for r ≥ 22 and every s with
1000·((r+1)s + 2^r − 2) ≤ 1047·rs, NOT every n ∈ [2^{rs}, 2^{r(s+1)}) has a Campbell formula
with ≤ (r+1)s + 2^r − 2 leaves. Task 293: primary text (arXiv:2403.20073v2, §3.1, Conjecture 1)
read: "Let r be a positive integer and let s be a nonnegative integer, ... not both r=1 and s=0.
Then ‖n‖₂ ≤ (r+1)s + 2^r − 2 for 2^{rs} ≤ n < 2^{r(s+1)}" — same bound, same half-open block,
universal in r, s, n; so the instance r = 22, s = 123361824 is a direct instance (pending review). -/

/-- poly-vs-exponential step: 3000 k + 28400 ≤ 2^k for k ≥ 20 -/
theorem lin_le_pow (k : ℕ) (hk : 20 ≤ k) : 3000 * k + 28400 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- the count bound is below half of the dyadic range once N ≥ 88400 -/
theorem count_lt_half (N : ℕ) (hN : 88400 ≤ N) : (N + 1) * F47 N < 2 ^ (N - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 N := ⟨_, rfl⟩
  have hk1 : N < 2 ^ (k + 1) := by
    rw [hk]; exact Nat.lt_pow_succ_log_self (by norm_num) N
  have hk0 : 2 ^ k ≤ N := by
    rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have hlin : 3000 * k + 28400 ≤ N := by
    by_cases h20 : 20 ≤ k
    · have := lin_le_pow k h20
      omega
    · omega
  unfold F47
  obtain ⟨j, hj⟩ : ∃ j, j = 47 * N / 1000 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (N + 85 * j + 107) / 5 := ⟨_, rfl⟩
  rw [← hj, ← hd]
  have hjN : j ≤ N := by omega
  have hp2 : (2 : ℕ) ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
  have hA1 : N + 1 ≤ 2 ^ (k + 1) := hk1
  have hA2 : N + j + 1 ≤ 2 ^ (k + 2) := by omega
  have hA3 : 2 * j + 2 ≤ 2 ^ (k + 2) := by omega
  have hP : (N + 1) * ((N + j + 1) * (2 * j + 2)) ≤ 2 ^ (3 * k + 5) := by
    have e : 3 * k + 5 = (k + 1) + ((k + 2) + (k + 2)) := by omega
    calc (N + 1) * ((N + j + 1) * (2 * j + 2))
        ≤ 2 ^ (k + 1) * (2 ^ (k + 2) * 2 ^ (k + 2)) :=
          Nat.mul_le_mul hA1 (Nat.mul_le_mul hA2 hA3)
      _ = 2 ^ (3 * k + 5) := by rw [e, ← pow_add, ← pow_add]
  have hexp : 3 * k + 5 + d + 1 ≤ N - 1 := by omega
  have hlt : (2 : ℕ) ^ (3 * k + 5 + d + 1) ≤ 2 ^ (N - 1) :=
    Nat.pow_le_pow_right (by norm_num) hexp
  have hsplit : (2 : ℕ) ^ (3 * k + 5 + d + 1) = 2 ^ (3 * k + 5) * 2 ^ d * 2 := by
    rw [← pow_add, ← pow_succ]
  have hre : (N + 1) * ((N + j + 1) * (2 * j + 2) * 2 ^ d)
      = (N + 1) * ((N + j + 1) * (2 * j + 2)) * 2 ^ d := by ring
  rw [hre]
  have hmul : (N + 1) * ((N + j + 1) * (2 * j + 2)) * 2 ^ d ≤ 2 ^ (3 * k + 5) * 2 ^ d :=
    Nat.mul_le_mul_right _ hP
  have hpos : 0 < (2 : ℕ) ^ (3 * k + 5) * 2 ^ d := by positivity
  generalize (N + 1) * ((N + j + 1) * (2 * j + 2)) * 2 ^ d = T at hmul ⊢
  generalize (2 : ℕ) ^ (3 * k + 5) * 2 ^ d = Q at hmul hpos hsplit
  omega

-- task 293 repair: exp 119 failed only here (DecidablePred for Finset.mem_filter at the
-- membership step); uniform_density47's filter instance is classical, so open Classical.
set_option exponentiation.threshold 2000 in
open Classical in
/-- abstract block contradiction from uniform_density47 -/
theorem block_contra (r s b : ℕ) (hA : 1000 * b ≤ 1047 * (r * s))
    (hrs : r * s + 1 ≤ r * (s + 1))
    (hB : (r * (s + 1) + 1) * F47 (r * (s + 1)) < 2 ^ (r * (s + 1) - 1)) :
    ¬ ∀ n, 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
        ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ b := by
  intro H
  obtain ⟨N, hN⟩ : ∃ N, N = r * (s + 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = r * s := ⟨_, rfl⟩
  rw [← hN] at hB H hrs
  rw [← hM] at hA H hrs
  have hcard : (Finset.Ico (2 ^ M) (2 ^ N)).card ≤ (N + 1) * F47 N := by
    refine (Finset.card_le_card ?_).trans (uniform_density47 N)
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨e, he, hl⟩ := H n hn.1 hn.2
    have hpos : 0 < (2 : ℕ) ^ M := by positivity
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, e, he, ?_⟩
    calc (2 : ℕ) ^ (1000 * e.leaves) ≤ 2 ^ (1047 * M) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ M) ^ 1047 := by rw [← pow_mul, Nat.mul_comm M 1047]
      _ ≤ n ^ 1047 := Nat.pow_le_pow_left hn.1 1047
  rw [Nat.card_Ico] at hcard
  have hMN : (2 : ℕ) ^ M * 2 ≤ 2 ^ N := by
    calc (2 : ℕ) ^ M * 2 = 2 ^ (M + 1) := (pow_succ 2 M).symm
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hrs
  have hN1 : (2 : ℕ) ^ (N - 1) * 2 = 2 ^ N := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  generalize (N + 1) * F47 N = T at hcard hB
  omega

/-- every r ≥ 22: the block bound fails at every s satisfying the linear condition -/
theorem block_bound_fails (r s : ℕ) (hr : 22 ≤ r)
    (hA : 1000 * ((r + 1) * s + 2 ^ r - 2) ≤ 1047 * (r * s)) :
    ¬ ∀ n, 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
        ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ (r + 1) * s + 2 ^ r - 2 := by
  have h1 : (r + 1) * s = r * s + s := by ring
  have h2 : r * (s + 1) = r * s + r := by ring
  have h3 : (2 : ℕ) ^ 22 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  have hN : 88400 ≤ r * (s + 1) := by
    rw [h2]; rw [h1] at hA
    generalize r * s = P at hA ⊢
    generalize (2 : ℕ) ^ r = R at hA h3
    omega
  exact block_contra r s _ hA (by rw [h2]; omega) (count_lt_half _ hN)

/-- r = 22, all s ≥ s0(22) = 123361824 (direct, independent of block_bound_fails) -/
theorem campbell_conj1_fails_r22_all (s : ℕ) (hs : 123361824 ≤ s) :
    ¬ ∀ n, 2 ^ (22 * s) ≤ n → n < 2 ^ (22 * (s + 1)) →
        ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ (22 + 1) * s + 2 ^ 22 - 2 := by
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  exact block_contra 22 s _ (by rw [h22]; omega) (by omega) (count_lt_half _ (by omega))

/-- explicit block r = 22, s = 123361824 (N = 2713960150): name kept for continuity; the
    "campbell" label is provisional until the quantifier check against the primary text. -/
theorem campbell_conj1_fails_r22 :
    ¬ ∀ n, 2 ^ (22 * 123361824) ≤ n → n < 2 ^ (22 * (123361824 + 1)) →
        ∃ e : MC.MExpr, MC.val e = n ∧ e.leaves ≤ (22 + 1) * 123361824 + 2 ^ 22 - 2 :=
  campbell_conj1_fails_r22_all 123361824 le_rfl

-- task 294 repair (exp 120): (1) a doc comment may not precede `open Classical in`
-- (parse error 1733:100), so `open Classical in` now comes first, as for block_contra;
-- (2) `by omega` for 0 < n failed (1743:53) -> explicit term; final omega -> explicit arithmetic.
open Classical in
/-- task 293: every dyadic range (2^(N-1), 2^N] with N ≥ 88400 contains an n such that every
    formula e for n has n^1047 < 2^(1000·leaves), i.e. B(n) > 1.047·log₂ n.  Infinitely many such n
    (the ranges are disjoint), so B(n) ~ log₂ n (Campbell eq. (13)) fails as an all-n asymptotic. -/
theorem dyadic_hard_exists (N : ℕ) (hN : 88400 ≤ N) :
    ∃ n, 2 ^ (N - 1) < n ∧ n ≤ 2 ^ N ∧
      ∀ e : MC.MExpr, MC.val e = n → n ^ 1047 < 2 ^ (1000 * e.leaves) := by
  by_contra H
  have hcard : (Finset.Ioc (2 ^ (N - 1)) (2 ^ N)).card ≤ (N + 1) * F47 N := by
    refine (Finset.card_le_card ?_).trans (uniform_density47 N)
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn.1
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hn0, hn.2⟩, ?_⟩
    by_contra hne
    exact H ⟨n, hn.1, hn.2, fun e he => not_le.mp (fun hl => hne ⟨e, he, hl⟩)⟩
  rw [Nat.card_Ioc] at hcard
  have hN1 : (2 : ℕ) ^ (N - 1) * 2 = 2 ^ N := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hsub : (2 : ℕ) ^ N - 2 ^ (N - 1) = 2 ^ (N - 1) :=
    Nat.sub_eq_of_eq_add (by rw [← hN1, mul_two])
  rw [hsub] at hcard
  have hB := count_lt_half N hN
  exact lt_irrefl _ (lt_of_le_of_lt hcard hB)

-- task 297 (uncompiled when written): explicit "infinitely many" corollary, so that the
-- limsup reading of dyadic_hard_exists is a kernel-checked statement, not a docstring remark.
-- Self-contained m < 2^m (avoids Mathlib/core signature drift of Nat.lt_two_pow_self).
theorem lt_two_pow_aux : ∀ m : ℕ, m < 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
    have h := lt_two_pow_aux m
    have hp : 0 < 2 ^ m := pow_pos (by norm_num) m
    calc m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt h
      _ < 2 ^ m + 2 ^ m := lt_add_of_pos_right _ hp
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_two]

/-- task 297: hard values are unbounded: for every m there is n > m all of whose formulas use
    more than (1047/1000)·log₂ n leaves.  Hence limsup B(n)/log₂ n ≥ 1047/1000. -/
theorem hard_unbounded (m : ℕ) :
    ∃ n, m < n ∧ ∀ e : MC.MExpr, MC.val e = n → n ^ 1047 < 2 ^ (1000 * e.leaves) := by
  obtain ⟨n, h1, _, h3⟩ := dyadic_hard_exists (m + 88401) (by omega)
  refine ⟨n, ?_, h3⟩
  have hm : m < 2 ^ (m + 88401 - 1) := by
    have hsub : m + 88401 - 1 = m + 88400 := by omega
    rw [hsub]
    exact lt_of_lt_of_le (lt_two_pow_aux m) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact lt_trans hm h1

end MK
