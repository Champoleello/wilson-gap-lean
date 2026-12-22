import MarkedSlabOperator

noncomputable section
open MeasureTheory Filter
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def markedConvolution (K J : X × X → ℂ) (z : X × X) :=
  ∫ y, K (z.1,y) * J (y,z.2) ∂μ

theorem markedKernelComposition (K J : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b)
    (hconv : Measurable (markedConvolution μ K J))
    (hbound : ∀ z, ‖markedConvolution μ K J z‖ ≤ a*b)
    (f : Lp ℂ 2 μ)
    (hi : ∀ x, Integrable (fun z : X × X => (K (x,z.1) * J z) * f z.2) (μ.prod μ)) :
    markedComplexKernelOp μ K hK a ha ka (markedComplexKernelOp μ J hJ b hb jb f) =
      markedComplexKernelOp μ (markedConvolution μ K J) hconv (a*b)
        (mul_nonneg ha hb) hbound f := by
  apply Lp.ext
  filter_upwards [markedComplexKernelOp_rep μ K hK a ha ka
    (markedComplexKernelOp μ J hJ b hb jb f),
    markedComplexKernelOp_rep μ (markedConvolution μ K J) hconv (a*b)
      (mul_nonneg ha hb) hbound f] with x hx hy
  rw [hx, hy]
  calc
    _ = ∫ y, ∫ z, (K (x,y) * J (y,z)) * f z ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [markedComplexKernelOp_rep μ J hJ b hb jb f] with y he
      rw [he]
      unfold markedComplexRow
      simp_rw [mul_assoc, integral_const_mul]
    _ = ∫ z, ∫ y, (K (x,y) * J (y,z)) * f z ∂μ ∂μ :=
      integral_integral_swap (hi x)
    _ = _ := by
      unfold markedComplexRow markedConvolution
      apply integral_congr_ae
      filter_upwards with z
      rw [integral_mul_const]

theorem markedConvolutionMeasurable (K J : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J) :
    Measurable (markedConvolution μ K J) :=
  (((hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hJ.comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable.integral_prod_right').measurable

theorem markedConvolutionBound (K J : X × X → ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b) (z : X × X) :
    ‖markedConvolution μ K J z‖ ≤ a*b := by
  calc
    _ ≤ ∫ y, ‖K (z.1,y) * J (y,z.2)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, a*b ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const _) (Eventually.of_forall fun y => by
        change ‖K (z.1,y) * J (y,z.2)‖ ≤ a*b
        rw [norm_mul]
        exact mul_le_mul (ka _) (jb _) (norm_nonneg _) ha)
    _ = _ := by simp

theorem markedKernelComposition_actual (K J : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b)
    (f : Lp ℂ 2 μ) :
    markedComplexKernelOp μ K hK a ha ka (markedComplexKernelOp μ J hJ b hb jb f) =
      markedComplexKernelOp μ (markedConvolution μ K J)
        (markedConvolutionMeasurable μ K J hK hJ) (a*b)
        (mul_nonneg ha hb) (markedConvolutionBound μ K J a b ha hb ka jb) f := by
  apply markedKernelComposition
  intro x
  refine (((((Lp.memLp f).integrable (by norm_num)).norm.comp_snd μ)).const_mul (a*b)).mono' ?_ ?_
  · exact (((hK.comp (measurable_const.prodMk measurable_fst)).mul hJ).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f).comp_snd
  · filter_upwards with z
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ka _) (jb _) (norm_nonneg _) ha) (norm_nonneg _)

#print axioms markedKernelComposition_actual
#print axioms markedKernelComposition
end YangMills.PurityGap
