import MarkedKernelComposition
import PurityGapWilsonOperatorTruncV2

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

variable {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def realFeatureKernel (s : Finset I) (φ : I → X → ℝ) (z : X × X) : ℂ :=
  ∑ i ∈ s, ((φ i z.1 * φ i z.2 : ℝ) : ℂ)

theorem realFeatureKernelSquare (s : Finset I) (φ : I → X → ℝ)
    (h : ∀ i ∈ s, MemLp (φ i) 2 μ) (z : X × X) :
    markedConvolution μ (realFeatureKernel s φ) (realFeatureKernel s φ) z =
      ∑ i ∈ s, ∑ j ∈ s, (φ i z.1 : ℂ) *
        ((∫ y, φ i y * φ j y ∂μ : ℝ) : ℂ) * (φ j z.2 : ℂ) := by
  simp only [markedConvolution, realFeatureKernel]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hp (i j) (hi : i ∈ s) (hj : j ∈ s) :
      Integrable (fun y => (φ i y * φ j y : ℝ)) μ :=
    (h i hi).integrable_mul (h j hj)
  have hk (i j) (hi : i ∈ s) (hj : j ∈ s) :
      Integrable (fun y => ((φ i z.1 : ℂ) * φ i y) * (φ j y * φ j z.2)) μ := by
    convert ((((hp i j hi hj).const_mul (φ i z.1)).mul_const (φ j z.2)).ofReal) using 1
    funext y
    change ((φ i z.1 : ℂ) * φ i y) * (φ j y * φ j z.2) =
      ((φ i z.1 * (φ i y * φ j y) * φ j z.2 : ℝ) : ℂ)
    push_cast
    ring
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum s (fun j hj => hk i j hi hj)]
    apply Finset.sum_congr rfl
    intro j hj
    have he : (fun y => ((φ i z.1 : ℂ) * φ i y) * (φ j y * φ j z.2)) =
      (fun y => ((φ i z.1 : ℂ) * ((φ i y * φ j y : ℝ) : ℂ)) * φ j z.2) := by
      funext y
      push_cast
      ring
    rw [he, integral_mul_const, integral_const_mul, integral_complex_ofReal]
  · intro i hi
    exact integrable_finsetSum _ (fun j hj => hk i j hi hj)

#print axioms realFeatureKernelSquare
end YangMills.PurityGap

namespace YangMills.PurityGap

theorem wilsonTaylorSquareFeatures {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) (z : WilsonSlice g L × WilsonSlice g L) :
    let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
    let s := wilsonFeatureSet g L N
    let φ : WilsonFeatureIndex g L → WilsonSlice g L → ℝ :=
      fun i => WilsonTaylorFeature β haar i.1 i.2
    let J : WilsonSlice g L × WilsonSlice g L → ℂ :=
      fun w => (WilsonTaylorTrunc β haar N w.1 w.2 : ℂ)
    markedConvolution μ J J z =
      ∑ i ∈ s, ∑ j ∈ s, (φ i z.1 : ℂ) *
        ((∫ y, φ i y * φ j y ∂μ : ℝ) : ℂ) * (φ j z.2 : ℂ) := by
  classical
  dsimp only
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  have he : (fun w : WilsonSlice g L × WilsonSlice g L => (WilsonTaylorTrunc β haar N w.1 w.2 : ℂ)) =
      realFeatureKernel (wilsonFeatureSet g L N) (fun i => WilsonTaylorFeature β haar i.1 i.2) := by
    funext w
    rw [WilsonTaylorTrunc_features β hβ]
    simp [realFeatureKernel, wilsonFeatureSet, Finset.sum_sigma]
  rw [he]
  exact realFeatureKernelSquare μ _ _ (fun i _ => memLp_WilsonTaylorFeature β haar i.1 i.2) z

#print axioms wilsonTaylorSquareFeatures
end YangMills.PurityGap
