import MarkedWilsonTaylorReify
import MarkedFiniteKernelAssembly
import PurityGapWilsonOperatorLimitV7

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory
namespace YangMills.PurityGap
local instance finiteTraceSpatialProb {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonSpatialHaar (L := L) haar) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))

theorem markedWilsonTaylorSquareTrace {ι : Type*} {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := L) haar)))
    (K : WilsonSlice g L × WilsonSlice g L → ℂ)
    (hK : Measurable K) (a : ℝ) (ha : 0 ≤ a) (ka : ∀ z, ‖K z‖ ≤ a) :
    let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
    let J : WilsonSlice g L × WilsonSlice g L → ℂ :=
      fun z => (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ)
    ∀ (hJ : Measurable J) (b : ℝ) (hb : 0 ≤ b) (jb : ∀ z, ‖J z‖ ≤ b),
    let C := markedConvolution μ J J
    let A := markedComplexKernelOp μ K hK a ha ka
    let B := markedComplexKernelOp μ C (markedConvolutionMeasurable μ J J hJ hJ)
      (b*b) (mul_nonneg hb hb) (markedConvolutionBound μ J J b b hb hb jb jb)
    markedDiagonal μ e A B = ∫ z : WilsonSlice g L × WilsonSlice g L,
      K z * C (z.2,z.1) ∂μ.prod μ := by
  dsimp only
  intro hJ b hb jb
  obtain ⟨u,v,h⟩ := markedWilsonTaylorSquareReify (L := L) β hβ haar N
  exact markedFiniteKernelAssembly _ e K _ hK _ a _ ha _ ka _
    ((wilsonFeatureSet g L N).product (wilsonFeatureSet g L N)) u v h

#print axioms markedWilsonTaylorSquareTrace
end YangMills.PurityGap
