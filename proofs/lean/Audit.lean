/-
Axiom Research — audit file for the 2-complexity results.
Run:  lake env lean Audit.lean   and compare with audit.expected
Every listed theorem must depend only on [propext, Classical.choice, Quot.sound].
-/
import AxiomIC
open AxiomIC AxiomIC.Two

-- Definitions (faithfulness: see AxiomIC/Two/Faithfulness.lean)
#print AxiomIC.Two.val2
#print AxiomIC.Two.C2
#check @C2_two_eq
#check @C2_isLeast_split

-- Theorem A (AX-IC-0004), unconditional
#check @C2_two_pow_mul_six_pow_eq
#check @C2_two_pow_mul_ten_pow_eq
#print axioms C2_two_pow_mul_six_pow_eq
#print axioms C2_two_pow_mul_ten_pow_eq

-- Theorem B (AX-IC-0005): Zhang's Conjecture 2 is false; bounds; limits
#check @zhang_conj2_six_false
#check @zhang_conj2_ten_false
#check @C2_two_pow_mul_six_pow_le
#check @C2_two_pow_mul_ten_pow_le
#check @lim_six
#check @lim_ten
#print axioms zhang_conj2_six_false
#print axioms zhang_conj2_ten_false
#print axioms C2_two_pow_mul_six_pow_le
#print axioms C2_two_pow_mul_ten_pow_le
#print axioms lim_six
#print axioms lim_ten

-- Zhang's Corollary 2 (re-proved), literal statement
#check @zhang_cor2_literal
#print axioms zhang_cor2_literal

-- Consequences for Zhang's Questions 2(2) (l = 2) and 4
#check @zhang_q2_2_l2_false
#check @zhang_q4_false
#print axioms zhang_q2_2_l2_false
#print axioms zhang_q4_false

-- EXTENSION (conditional on Zhang's Corollary 4, an explicit hypothesis)
#print AxiomIC.Two.ZhangCor4
#check @C2_two_pow_mul_six_pow_eq_ext
#check @C2_two_pow_mul_ten_pow_eq_ext
#print axioms C2_two_pow_mul_six_pow_eq_ext
#print axioms C2_two_pow_mul_ten_pow_eq_ext

-- Zhang's Question 3 (general l > 1), answered positively
#print AxiomIC.Ell.A
#check @AxiomIC.Ell.zhang_q3
#check @AxiomIC.Ell.CL_two_eq_C2
#print axioms AxiomIC.Ell.zhang_q3
#print axioms AxiomIC.Ell.CL_two_eq_C2

-- Zhang's Corollary 4 and the level-2 classification, proved; extension now unconditional
#print AxiomIC.Two.Form2
#check @band_invariant
#check @zhangCor4_holds
#check @C2_two_pow_mul_six_pow_eq_r12
#check @C2_two_pow_mul_ten_pow_eq_r7
#print axioms zhangCor4_holds
#print axioms C2_two_pow_mul_six_pow_eq_r12
#print axioms C2_two_pow_mul_ten_pow_eq_r7

-- Zhang's Theorem 1 (both parts, both directions), formally verified
#print AxiomIC.Two.ZhangForms
#check @zhang_thm1_1
#check @zhang_thm1_2
#print axioms zhang_thm1_1
#print axioms zhang_thm1_2

-- 2-complexity bounds addition-chain length: ℓ(n) ≤ ‖n‖₂
#print AxiomIC.Two.IsChain
#check @chainLen_le_C2
#print axioms chainLen_le_C2

-- CONDITIONAL on Thurber (1973), stated literally as the hypothesis `ThurberThm`
#print AxiomIC.Two.ThurberThm
#check @C2_two_pow_mul_six_pow_eq_r14
#check @C2_two_pow_mul_ten_pow_eq_r8
#print axioms C2_two_pow_mul_six_pow_eq_r14
#print axioms C2_two_pow_mul_ten_pow_eq_r8

-- improved asymptotic bound: lim ‖6^r‖₂/r ≤ 23/8
#check @lim_six_23_8
#print axioms lim_six_23_8

-- AX-IC-0011 for levels 1 and 2 (mantissa bounds, sharp)
#check @mantissa_level1
#check @mantissa_level2
#print axioms mantissa_level2
