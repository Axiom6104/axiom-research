import AxiomIC
open AxiomIC AxiomIC.Two

-- Definitions under audit
#print AxiomIC.Two.val2
#print AxiomIC.Two.C2
#print AxiomIC.Two.ZhangCor2
#print AxiomIC.Two.ZhangCor4
#print AxiomIC.Two.wt

-- AX-IC-0005 (unconditional)
#check @zhang_conj2_six_false
#check @zhang_conj2_ten_false
#check @C2_two_pow_mul_six_pow_le
#check @C2_two_pow_mul_ten_pow_le
#check @C2_six_pow_16k
#check @C2_ten_pow_10k
#print axioms zhang_conj2_six_false
#print axioms zhang_conj2_ten_false
#print axioms C2_two_pow_mul_six_pow_le
#print axioms C2_two_pow_mul_ten_pow_le
#print axioms C2_six_pow_16k
#print axioms C2_ten_pow_10k

-- AX-IC-0004 (conditional on the explicit hypotheses ZhangCor2, ZhangCor4)
#check @C2_two_pow_mul_six_pow
#check @C2_two_pow_mul_ten_pow
#check @L3
#check @L5
#print axioms C2_two_pow_mul_six_pow
#print axioms C2_two_pow_mul_ten_pow

-- Sanity / non-vacuity checks
example : wt 6560 = 5 := by rw [wt_eq_wtF (f := 20) (by norm_num)]; decide
example : wt 0 = 0 := rfl
example : val2 cert3 = 86093442 := by decide
-- C2 values derived from the theorems agree with the exact table:
example : C2 (2 ^ 4) = 4 := C2_two_pow (by norm_num)
-- the hypotheses are not refuted by a trivial instance (2-complexity of 14 = 5, weight 3):
-- ZhangCor2 at n = 14 demands 28 ≤ 2^C2 14; we can prove C2 14 ≥ 4 unconditionally:
example : 4 ≤ C2 14 := C2_ge_of_lt (k := 3) (by norm_num) (by norm_num) (by norm_num)

-- Zhang's Corollary 2: proved (no longer a hypothesis)
#check @zhangCor2_holds
#print axioms zhangCor2_holds
-- AX-IC-0004, now conditional only on Zhang's Corollary 4
#check @C2_two_pow_mul_six_pow_cor4
#check @C2_two_pow_mul_ten_pow_cor4
#print axioms C2_two_pow_mul_six_pow_cor4
#print axioms C2_two_pow_mul_ten_pow_cor4
-- Improved asymptotic bounds (unconditional)
#check @C2_six_pow_48k
#check @C2_ten_pow_30k
#print axioms C2_six_pow_48k
#print axioms C2_ten_pow_30k

-- AX-IC-0004, UNCONDITIONAL (no Zhang hypotheses at all)
#check @C2_two_pow_mul_six_pow_eq
#check @C2_two_pow_mul_ten_pow_eq
#check @L3U
#check @L5U
#print axioms C2_two_pow_mul_six_pow_eq
#print axioms C2_two_pow_mul_ten_pow_eq
-- the specific lower bounds used for s = 1
#check @lb_13120
#check @lb_39364
#check @lb_6248
