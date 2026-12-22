import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem l2_integral_norm_le (f : Lp ℝ 2 μ) : (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ := by
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f),
    ← toReal_eLpNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

theorem kernelRowL2Bound (K : X → X → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hK : ∀ x y, ‖K x y‖ ≤ ε) (f : Lp ℝ 2 μ) (x : X) :
    ‖∫ y, K x y * f y ∂μ‖ ≤ ε * ‖f‖ := by
  calc
    _ ≤ ∫ y, ‖K x y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ε * ‖f y‖ ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact ((Lp.memLp f).integrable (by norm_num)).norm.const_mul ε
      · exact Eventually.of_forall fun y => by
          change ‖K x y * f y‖ ≤ ε * ‖f y‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)
    _ = ε * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
    _ ≤ ε * ‖f‖ := mul_le_mul_of_nonneg_left (l2_integral_norm_le μ f) hε

theorem kernelOperatorNormLE (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (K : X → X → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hK : ∀ x y, ‖K x y‖ ≤ ε)
    (rep : ∀ f : Lp ℝ 2 μ, (fun x => (A f) x) =ᵐ[μ]
      (fun x => ∫ y, K x y * f y ∂μ)) : ‖A‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro f
  have hh : ∀ᵐ x ∂μ, ‖(A f) x‖ ≤ ε * ‖f‖ := by
    filter_upwards [rep f] with x hx
    rw [hx]
    exact kernelRowL2Bound μ K ε hε hK f x
  have hb := Lp.norm_le_of_ae_bound (mul_nonneg hε (norm_nonneg f)) hh
  have hmass : measureUnivNNReal μ = 1 := by
    unfold measureUnivNNReal
    simp
  simpa [hmass] using hb

open scoped InnerProductSpace BigOperators

def featureOperator {ι : Type*} (s : Finset ι) (φ : ι → Lp ℝ 2 μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)

theorem featureOperator_positive {ι : Type*} (s : Finset ι) (φ : ι → Lp ℝ 2 μ)
    (f : Lp ℝ 2 μ) : 0 ≤ inner ℝ f (featureOperator μ s φ f) := by
  classical
  unfold featureOperator
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, real_inner_comm (φ i) f]
  exact mul_self_nonneg _

theorem featureOperator_rep {ι : Type*} (s : Finset ι) (φ : ι → Lp ℝ 2 μ)
    (f : Lp ℝ 2 μ) :
    (fun x => (featureOperator μ s φ f) x) =ᵐ[μ]
      (fun x => ∫ y, (∑ i ∈ s, φ i x * φ i y) * f y ∂μ) := by
  classical
  unfold featureOperator
  simp only [ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]
  have hsm : ∀ᵐ x ∂μ, ∀ i ∈ s,
      (inner ℝ (φ i) f • φ i) x = inner ℝ (φ i) f * φ i x := by
    refine (ae_ball_iff s.countable_toSet).2 fun i hi => ?_
    exact Lp.coeFn_smul (inner ℝ (φ i) f) (φ i)
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => inner ℝ (φ i) f • φ i), hsm] with x hx hs
  rw [hx, Finset.sum_congr rfl hs]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul, L2.inner_def]
    simp [Real.inner_apply, mul_comm]
  · intro i hi
    simpa [Real.inner_apply, mul_comm] using (L2.integrable_inner (𝕜 := ℝ) (φ i) f).const_mul (φ i x)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.l2_integral_norm_le
#print axioms YangMills.PurityGap.kernelRowL2Bound
#print axioms YangMills.PurityGap.kernelOperatorNormLE

#print axioms YangMills.PurityGap.featureOperator_positive
#print axioms YangMills.PurityGap.featureOperator_rep
