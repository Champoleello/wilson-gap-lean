import MarkedHaarCoefficient
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def markedComplexRow (K : X × X → ℂ) (f : Lp ℂ 2 μ) (x : X) :=
  ∫ y, K (x,y) * f y ∂μ

theorem markedComplexL1Bound (f : Lp ℂ 2 μ) : (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ := by
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f),
    ← toReal_eLpNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable f))

variable (K : X × X → ℂ) (hK : Measurable K)
  (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖K z‖ ≤ C)

include hK hbound in
theorem markedComplexIntegrableRow (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => K (x,y) * f y) μ := by
  refine (((Lp.memLp f).integrable (by norm_num)).norm.const_mul C).mono' ?_ ?_
  · exact (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  · filter_upwards with y
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hbound (x,y)) (norm_nonneg (f y))

include hC hbound in
theorem markedComplexRowBound (f : Lp ℂ 2 μ) (x : X) :
    ‖markedComplexRow μ K f x‖ ≤ C * ‖f‖ := by
  calc
    _ ≤ ∫ y, ‖K (x,y) * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact ((Lp.memLp f).integrable (by norm_num)).norm.const_mul C
      · exact Eventually.of_forall fun y => by
          change ‖K (x,y) * f y‖ ≤ C * ‖f y‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbound (x,y)) (norm_nonneg _)
    _ = C * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (markedComplexL1Bound μ f) hC

def markedComplexRowMem (f : Lp ℂ 2 μ) : MemLp (markedComplexRow μ K f) 2 μ :=
  MemLp.of_bound
    ((hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right')
    (C * ‖f‖) (Eventually.of_forall (markedComplexRowBound μ K C hC hbound f))

def markedComplexKernelLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (markedComplexRowMem μ K hK C hC hbound f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(markedComplexRowMem μ K hK C hC hbound (f+g)).coeFn_toLp,
      Lp.coeFn_add ((markedComplexRowMem μ K hK C hC hbound f).toLp _)
        ((markedComplexRowMem μ K hK C hC hbound g).toLp _),
      (markedComplexRowMem μ K hK C hC hbound f).coeFn_toLp,
      (markedComplexRowMem μ K hK C hC hbound g).coeFn_toLp] with x hx hsum hf hg
    rw [hx, hsum, Pi.add_apply, hf, hg]
    unfold markedComplexRow
    rw [← integral_add (markedComplexIntegrableRow μ K hK C hbound f x)
      (markedComplexIntegrableRow μ K hK C hbound g x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(markedComplexRowMem μ K hK C hC hbound (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((markedComplexRowMem μ K hK C hC hbound f).toLp _),
      (markedComplexRowMem μ K hK C hC hbound f).coeFn_toLp] with x hx hs hf
    simp only [RingHom.id_apply]
    rw [hx, hs, Pi.smul_apply, hf]
    unfold markedComplexRow
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

def markedComplexKernelOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (markedComplexKernelLinear μ K hK C hC hbound).mkContinuous C fun f => by
    have hh : ∀ᵐ x ∂μ, ‖(markedComplexKernelLinear μ K hK C hC hbound f) x‖ ≤ C * ‖f‖ := by
      filter_upwards [(markedComplexRowMem μ K hK C hC hbound f).coeFn_toLp] with x hx
      change ‖((markedComplexRowMem μ K hK C hC hbound f).toLp _) x‖ ≤ _
      rw [hx]
      exact markedComplexRowBound μ K C hC hbound f x
    have hmass : measureUnivNNReal μ = 1 := by unfold measureUnivNNReal; simp
    simpa [hmass] using Lp.norm_le_of_ae_bound (mul_nonneg hC (norm_nonneg f)) hh

theorem markedComplexKernelOp_rep (f : Lp ℂ 2 μ) :
    (fun x => (markedComplexKernelOp μ K hK C hC hbound f) x) =ᵐ[μ] markedComplexRow μ K f :=
  (markedComplexRowMem μ K hK C hC hbound f).coeFn_toLp

#print axioms markedComplexKernelOp_rep
end YangMills.PurityGap

namespace YangMills.PurityGap

open scoped InnerProductSpace
variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedProductMem (u v : Lp ℂ 2 μ) :
    MemLp (fun z : X × X => u z.1 * star (v z.2)) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm ?_).2
  · simpa only [norm_mul, norm_star, mul_pow] using
      ((Lp.memLp u).integrable_norm_pow (p := 2) (by decide)).mul_prod
        ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))
  · exact (Lp.aestronglyMeasurable u).comp_fst.mul
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v).comp_snd)

def markedProduct (u v : Lp ℂ 2 μ) : Lp ℂ 2 (μ.prod μ) :=
  (markedProductMem μ u v).toLp _

theorem markedProductPairing (u v x y : Lp ℂ 2 μ) :
    ⟪markedProduct μ u v, markedProduct μ x y⟫_ℂ =
      ⟪u,x⟫_ℂ * star ⟪v,y⟫_ℂ := by
  simp only [L2.inner_def, RCLike.inner_apply]
  change _ = _ * starRingEnd ℂ (∫ a, y a * star (v a) ∂μ)
  rw [← integral_conj, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [(markedProductMem μ u v).coeFn_toLp, (markedProductMem μ x y).coeFn_toLp] with z h1 h2
  change _ * star ((markedProduct μ u v) z) =
    (x z.1 * star (u z.1)) * star (y z.2 * star (v z.2))
  rw [show (markedProduct μ u v) z = _ from h1, show (markedProduct μ x y) z = _ from h2]
  simp only [star_mul, star_star]
  ring

theorem markedProductOrthonormal (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    Orthonormal ℂ (fun ij : ι × ι => markedProduct μ (b ij.1) (b ij.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [markedProductPairing, orthonormal_iff_ite.mp b.orthonormal,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : i = k <;> by_cases hh : j = l <;> simp [h, hh]

#print axioms markedProductOrthonormal
end YangMills.PurityGap

namespace YangMills.PurityGap

open scoped InnerProductSpace
variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (K : X × X → ℂ) (hK : Measurable K)
  (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖K z‖ ≤ C)

def markedKernelMem : MemLp K 2 (μ.prod μ) :=
  MemLp.of_bound hK.aestronglyMeasurable C (Eventually.of_forall hbound)

theorem markedComplexKernelCoefficient (u v : Lp ℂ 2 μ) :
    ⟪u, markedComplexKernelOp μ K hK C hC hbound v⟫_ℂ =
      ⟪markedProduct μ u v, (markedKernelMem μ K hK C hbound).toLp K⟫_ℂ := by
  have hi : Integrable (fun z : X × X => (star (u z.1) * K z) * v z.2)
      (μ.prod μ) := by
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
            (mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  rw [markedHaarCoefficient μ _ (fun x y => K (x,y)) u v
    (markedComplexKernelOp_rep μ K hK C hC hbound v) hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(markedKernelMem μ K hK C hbound).coeFn_toLp,
    (markedProductMem μ u v).coeFn_toLp] with z h1 h2
  change _ = ((markedKernelMem μ K hK C hbound).toLp K) z * star ((markedProduct μ u v) z)
  rw [h1, show (markedProduct μ u v) z = _ from h2]
  simp only [star_mul, star_star]
  ring

theorem markedComplexKernelHS (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    let A := markedComplexKernelOp μ K hK C hC hbound
    Summable (fun ij : ι × ι => ‖⟪b ij.1, A (b ij.2)⟫_ℂ‖ ^ 2) ∧
      (∑' ij : ι × ι, ‖⟪b ij.1, A (b ij.2)⟫_ℂ‖ ^ 2) ≤
        ‖(markedKernelMem μ K hK C hbound).toLp K‖ ^ 2 := by
  exact markedHaarHSEstimate μ b _ (markedProductOrthonormal μ b) _ _
    (fun ij => markedComplexKernelCoefficient μ K hK C hC hbound (b ij.1) (b ij.2))

#print axioms markedComplexKernelCoefficient
#print axioms markedComplexKernelHS
end YangMills.PurityGap
