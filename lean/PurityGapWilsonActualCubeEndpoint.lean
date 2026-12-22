import PurityGapWilsonActualCubeGap
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

theorem aCube_ratio_le_exp {g : GaugeGroup}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (β : ℝ) (hβ : 0 ≤ β) (t n : ℕ)
    (hlo : 2*(aLength t).val ≤ (aLength n).val)
    (hbase : aCubeX haar β hβ t ≤ 1/8192) (j : ℕ) (hj : 1 ≤ j) :
    an_physicalLambda (L := aCube n) haar β hβ j /
      an_physicalLambda (L := aCube n) haar β hβ 0 ≤
      Real.exp (-(Real.log (63/32 : ℝ)) / ((aLength t).val : ℝ)) := by
  let r := an_physicalLambda (L := aCube n) haar β hβ
  let u : ℝ := 32/63
  have hp := an_physicalLambda_zero_pos (L := aCube n) haar β hβ
  have h0 : 0 ≤ r j / r 0 := div_nonneg (an_physicalLambda_nonneg haar β hβ j) hp.le
  have h1 : r j / r 0 ≤ r 1 / r 0 :=
    div_le_div_of_nonneg_right (an_physicalLambda_antitone haar β hβ hj) hp.le
  have hpow : (r j / r 0)^(aLength t).val ≤ u :=
    (pow_le_pow_left₀ h0 h1 _).trans (aCube_firstRatio_pow haar β hβ t n hlo hbase)
  change r j / r 0 ≤ _
  rcases h0.eq_or_lt with hz | hz
  · rw [← hz]
    exact (Real.exp_pos _).le
  · have logbound := Real.log_le_log (pow_pos hz _) hpow
    rw [Real.log_pow] at logbound
    have hn : (0 : ℝ) < ((aLength t).val : ℝ) := by unfold aLength; positivity
    have hc : Real.log u = -Real.log (63/32 : ℝ) := by
      rw [show u = (63/32 : ℝ)⁻¹ by norm_num [u], Real.log_inv]
    have h : Real.log (r j / r 0) ≤ -(Real.log (63/32 : ℝ)) / ((aLength t).val : ℝ) :=
      (le_div_iff₀ hn).2 (by rw [← hc]; simpa only [mul_comm] using logbound)
    exact (Real.exp_log hz).symm.le.trans (Real.exp_le_exp.mpr h)

theorem McircleAt_actual_cube_ratio {g : GaugeGroup} (C : WilsonFamily g)
    (k p t n : ℕ) (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p (t+2))
    (hlo : 2*(aLength t).val ≤ (aLength n).val) (j : ℕ) (hj : 1 ≤ j) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ j /
      an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ 0 ≤
      Real.exp (-(Real.log (63/32 : ℝ)) / ((aLength t).val : ℝ)) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  exact aCube_ratio_le_exp C.haar (C.beta k p) hβ t n hlo
    (aCubeX_small_of_McircleAt C k p t hβ hM) j hj

theorem McircleAt_actual_cube_ratio_physical_units {g : GaugeGroup} (C : WilsonFamily g)
    (k p t n : ℕ) (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p (t+2))
    (hlo : 2*(aLength t).val ≤ (aLength n).val) (j : ℕ) (hj : 1 ≤ j)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hcut : ((aLength t).val : ℝ) ≤ ((C.denominator k).val : ℝ)*t₀) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ j /
      an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ 0 ≤
      Real.exp (-(Real.log (63/32 : ℝ) / t₀) / ((C.denominator k).val : ℝ)) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  apply (McircleAt_actual_cube_ratio C k p t n hβ hM hlo j hj).trans
  apply Real.exp_le_exp.mpr
  have ha : (0 : ℝ) < ((aLength t).val : ℝ) := by unfold aLength; positivity
  have hb : (0 : ℝ) < ((C.denominator k).val : ℝ) := by positivity
  have hc : 0 ≤ Real.log (63/32 : ℝ) := Real.log_nonneg (by norm_num)
  have he := div_le_div_of_nonneg_left hc ha hcut
  rw [div_mul_eq_div_div_swap] at he
  simpa only [neg_div] using neg_le_neg he

#print axioms McircleAt_actual_cube_ratio
#print axioms McircleAt_actual_cube_ratio_physical_units
end YangMills.PurityGap

