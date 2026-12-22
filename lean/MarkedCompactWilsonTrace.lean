import MarkedCompactIntegral
import MarkedWilsonTraceLimit

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap
set_option maxHeartbeats 2000000

theorem markedCompactWilsonTrace {ι : Type*} {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := L) haar)))
    (K : WilsonSlice g L × WilsonSlice g L → ℂ) (hK : Continuous K) :
    let μ : Measure (WilsonSlice g L) := Measure.pi fun _ => haar
    let J : WilsonSlice g L × WilsonSlice g L → ℂ := fun z => (publicWilsonKernel β haar z.1 z.2 : ℂ)
    let C := markedConvolution μ J J
    ∃ (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      (∀ f : Lp ℂ 2 μ, (fun x => (A f) x) =ᵐ[μ] markedComplexRow μ K f) ∧
      (∀ f : Lp ℂ 2 μ, (fun x => (B f) x) =ᵐ[μ] markedComplexRow μ C f) ∧
      markedDiagonal μ e A B = ∫ z : WilsonSlice g L × WilsonSlice g L, K z * C (z.2,z.1) ∂μ.prod μ := by
  dsimp only
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  let μ := wilsonSpatialHaar (L := L) haar
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let J : WilsonSlice g L × WilsonSlice g L → ℂ := fun z => (publicWilsonKernel β haar z.1 z.2 : ℂ)
  let C := markedConvolution μ J J
  have hJ : Continuous J := Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint β hβ haar)
  obtain ⟨a,ha,ka⟩ := markedCompactNormBound K hK
  obtain ⟨M,hM,j⟩ := markedCompactNormBound J hJ
  let A := markedComplexKernelOp μ K hK.measurable a ha ka
  let B := markedComplexKernelOp μ C (markedConvolutionMeasurable μ J J hJ.measurable hJ.measurable)
    (M*M) (mul_nonneg hM hM) (markedConvolutionBound μ J J M M hM hM j j)
  refine ⟨A,B,markedComplexKernelOp_rep μ K hK.measurable a ha ka,
    markedComplexKernelOp_rep μ C _ _ _ _, ?_⟩
  exact markedWilsonTraceLimit β hβ haar e K hK.measurable a ha ka M hM j hJ.measurable
    (fun N => (Complex.continuous_ofReal.comp (continuous_wilsonTaylorTrunc_joint β hβ haar N)).measurable)

#print axioms markedCompactWilsonTrace
end YangMills.PurityGap
