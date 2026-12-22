import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace YangMills.PurityGap

theorem scalarConversion {X ψ : ℝ} (hd : ψ ≤ 1 / 4097)
    (hq : Real.exp (-ψ) ≤ Real.exp (-X))
    (hh : Real.exp (-ψ) ≤ (Real.exp (-X))^2 + (1 - Real.exp (-X))^2) :
    X ≤ 1 / 8192 := by
  let q := Real.exp (-X)
  let u : ℝ := 268435456 / 268468225
  have hp := Real.add_one_le_exp (-ψ)
  have hlo : (3 : ℝ) / 4 ≤ q := by dsimp [q]; linarith
  by_contra! hX
  have ht := Real.add_one_le_exp (1 / 16384 : ℝ)
  have hs : (1 + (1 / 16384 : ℝ))^2 ≤ (Real.exp (1 / 16384 : ℝ))^2 := by
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hex : (268468225 : ℝ) / 268435456 ≤ Real.exp (1 / 8192) := by
    have hsum : (1 / 16384 : ℝ) + 1 / 16384 = 1 / 8192 := by norm_num
    simp only [pow_two] at hs
    rw [← Real.exp_add, hsum] at hs
    convert hs using 1 <;> norm_num
  have hu : Real.exp (-(1 / 8192 : ℝ)) ≤ u := by
    rw [Real.exp_neg]
    dsimp [u]
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hex
      (show (0 : ℝ) ≤ 268435456 / 268468225 by norm_num)
    nlinarith only [hmul]
  have hqu : q < u := lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hu
  have hprod : 0 < (u-q)*(u+q-1) := mul_pos (sub_pos.mpr hqu) (by linarith)
  have hm : q^2+(1-q)^2 < u^2+(1-u)^2 := by nlinarith
  have hc : u^2+(1-u)^2 < (1 : ℝ)-1/4097 := by norm_num [u]
  change Real.exp (-ψ) ≤ q^2+(1-q)^2 at hh
  have hpl : (1 : ℝ)-1/4097 ≤ Real.exp (-ψ) := by linarith only [hp, hd]
  exact (not_lt_of_ge hpl) (hh.trans_lt (hm.trans hc))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.scalarConversion
