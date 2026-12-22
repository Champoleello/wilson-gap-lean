import PurityGapWilsonActualCubeGap
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Spectral content of the original datum in the witness box itself. -/
noncomputable section
namespace YangMills.PurityGap.FiniteSeed
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {g : GaugeGroup}

theorem log8191 : (9:ℝ) < Real.log 8191 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 8191)).mpr
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith only [hh]

theorem expTail {x : ℝ} (h : x ≤ 1/8192) : Real.exp x - 1 ≤ 1/8191 := by
  have he := (Real.exp_le_exp.mpr h).trans (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/8192) (by norm_num))
  linarith only [he]

/-- The complete normalized trace with one ground state subtracted. -/
theorem traceTail (C : WilsonFamily g) (k p t : ℕ) (hβ : 0 ≤ C.beta k p)
    (hM : McircleAt C k p (t+2)) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    letI : NeZero (t+2) := ⟨by omega⟩
    an_normalizedTrace (L := aCube (aDouble t)) C.haar (C.beta k p) hβ (t+2) - 1 ≤
      1/8191 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  letI : NeZero (t+2) := ⟨by omega⟩
  have h := expTail (aCubeX_small_of_McircleAt C k p t hβ hM)
  unfold aCubeX aX at h
  have hp := an_normalizedTrace_one_le (L := aCube (aDouble t)) C.haar (C.beta k p) hβ (t+2)
    (by omega)
  change Real.exp (Real.log (an_normalizedTrace (L := aCube (aDouble t)) C.haar
    (C.beta k p) hβ (t+2))) - 1 ≤ _ at h
  rwa [Real.exp_log (zero_lt_one.trans_le hp)] at h

theorem finiteEnergy {P : ℕ} {D T r : ℝ} (hr : 0 < r)
    (hp : r^P ≤ 1/8191) (hT : 0 < T) (hcap : (P:ℝ) ≤ D*T) :
    9/T < Real.log 8191 / T ∧ Real.log 8191 / T ≤ -D * Real.log r := by
  have h := Real.log_le_log (pow_pos hr P) hp
  rw [Real.log_pow, one_div, Real.log_inv] at h
  have hl : Real.log r ≤ 0 := by
    by_contra! hpos
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) P) hpos.le
    linarith only [this,h,log8191]
  refine ⟨div_lt_div_of_pos_right log8191 hT, (div_le_iff₀ hT).mpr ?_⟩
  linarith only [h, mul_le_mul_of_nonpos_right hcap hl]

/-- If the ratio is zero the power bound still holds. The logarithm is
interpreted as a finite energy only in the positive case. -/
theorem witnessBox (C : WilsonFamily g) (k p t : ℕ) (hβ : 0 ≤ C.beta k p)
    (hM : McircleAt C k p (t+2)) {T : ℝ} (hT : 0 < T)
    (hcap : ((t+2:ℕ):ℝ) ≤ ((C.denominator k).val:ℝ)*T)
    (j : ℕ) (hj : 1 ≤ j) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    let levels := an_physicalLambda (L := aCube (aDouble t)) C.haar (C.beta k p) hβ
    let r := levels j / levels 0
    r^(t+2) ≤ 1/8191 ∧
    (0 < r → 9/T < Real.log 8191 / T ∧
      Real.log 8191 / T ≤ -((C.denominator k).val:ℝ) * Real.log r) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  letI : NeZero (t+2) := ⟨by omega⟩
  let L := aCube (aDouble t)
  let levels := an_physicalLambda (L := L) C.haar (C.beta k p) hβ
  have h₀ : 0 < levels 0 := an_physicalLambda_zero_pos C.haar (C.beta k p) hβ
  have hn : 0 ≤ levels j / levels 0 :=
    div_nonneg (an_physicalLambda_nonneg C.haar (C.beta k p) hβ j) h₀.le
  have h₁ : levels j / levels 0 ≤ levels 1 / levels 0 :=
    div_le_div_of_nonneg_right (an_physicalLambda_antitone C.haar (C.beta k p) hβ hj) h₀.le
  have hpow := (pow_le_pow_left₀ hn h₁ (t+2)).trans
    ((aRatio_one_pow_le_excited C.haar (C.beta k p) hβ L (t+2) (by omega)).trans
      (traceTail C k p t hβ hM))
  exact ⟨hpow,fun hr => finiteEnergy hr hpow hT hcap⟩

#print axioms log8191
#print axioms traceTail
#print axioms finiteEnergy
#print axioms witnessBox
end YangMills.PurityGap.FiniteSeed
