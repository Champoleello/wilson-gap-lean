import MarkedSlabOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint


noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YangMills.PurityGap
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem markedSlabPairIntegral (K : X × X → ℂ) (hK : Measurable K)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ z, ‖K z‖ ≤ C) (u v : Lp ℂ 2 μ) :
    ⟪u, markedComplexKernelOp μ K hK C hC hB v⟫_ℂ =
      ∫ z : X × X, (star (u z.1) * K z) * v z.2 ∂μ.prod μ := by
  have hi : Integrable (fun z : X × X => (star (u z.1) * K z) * v z.2) (μ.prod μ) := by
    refine ((((Lp.memLp u).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp v).integrable (by norm_num)).norm).const_mul C).mono' ?_ ?_
    · exact ((continuous_star.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u).comp_fst).mul hK.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable v).comp_snd
    · filter_upwards with z
      simp only [norm_mul, norm_star]
      calc
        ‖u z.1‖ * ‖K z‖ * ‖v z.2‖ ≤ ‖u z.1‖ * C * ‖v z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  exact markedHaarCoefficient μ _ (fun x y => K (x,y)) u v
    (markedComplexKernelOp_rep μ K hK C hC hB v) hi

/-- `B` here is the reflected *full* block, no matching of individual
  monomials is assumed. The real Wilson weights are inside K and J. -/
theorem markedSlabAdjoint_of_flip (K J : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, ‖K z‖ ≤ C) (hj : ∀ z, ‖J z‖ ≤ C)
    (hflip : ∀ z, J z = star (K z.swap)) :
    markedComplexKernelOp μ J hJ C hC hj =
      (markedComplexKernelOp μ K hK C hC hb).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  let B := markedComplexKernelOp μ J hJ C hC hj
  let A := markedComplexKernelOp μ K hK C hC hb
  change ⟪B u, v⟫_ℂ = ⟪u, A v⟫_ℂ
  calc
    ⟪B u,v⟫_ℂ = (starRingEnd ℂ) ⟪v,B u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = ∫ z : X × X, (star (u z.2) * K z.swap) * v z.1 ∂μ.prod μ := by
      rw [show ⟪v,B u⟫_ℂ = _ from markedSlabPairIntegral μ J hJ C hC hj v u,
        ← integral_conj]
      apply integral_congr_ae; filter_upwards with z
      change star ((star (v z.1) * J z) * u z.2) = _
      rw [hflip]; simp only [star_mul,star_star]; ring
    _ = ∫ z : X × X, (star (u z.1) * K z) * v z.2 ∂μ.prod μ :=
      integral_prod_swap (μ := μ) (ν := μ) (fun z : X × X => (star (u z.1) * K z) * v z.2)
    _ = ⟪u,A v⟫_ℂ := (markedSlabPairIntegral μ K hK C hC hb u v).symm

end YangMills.PurityGap

#print axioms YangMills.PurityGap.markedSlabAdjoint_of_flip
