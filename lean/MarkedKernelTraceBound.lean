import MarkedSlabOperator
import MarkedTraceControl

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedKernelTraceBound (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (K J : X × X → ℂ) (hK : Measurable K) (hJ : Measurable J)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (bc : ∀ z, ‖K z‖ ≤ c) (bd : ∀ z, ‖J z‖ ≤ d) :
    let A := markedComplexKernelOp μ K hK c hc bc
    let B := markedComplexKernelOp μ J hJ d hd bd
    ‖∑' i, ⟪b i, A (B (b i))⟫_ℂ‖ ≤
      ‖(markedKernelMem μ K hK c bc).toLp K‖ *
      ‖(markedKernelMem μ J hJ d bd).toLp J‖ := by
  dsimp only
  let A := markedComplexKernelOp μ K hK c hc bc
  let B := markedComplexKernelOp μ J hJ d hd bd
  obtain ⟨hAs, hAb⟩ := markedComplexKernelHS μ K hK c hc bc b
  obtain ⟨hBs, hBb⟩ := markedComplexKernelHS μ J hJ d hd bd b
  let e : ι × ι ≃ ι × ι := Equiv.prodComm ι ι
  have hBs' : Summable (fun p : ι × ι => ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2) :=
    e.summable_iff.mpr hBs
  have hBb' : (∑' p : ι × ι, ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2) ≤
      ‖(markedKernelMem μ J hJ d bd).toLp J‖ ^ 2 := by
    exact (e.tsum_eq (fun p : ι × ι => ‖⟪b p.1, B (b p.2)⟫_ℂ‖ ^ 2)).le.trans hBb
  exact markedHilbertTraceBound b A B _ _ (norm_nonneg _) (norm_nonneg _) hAs hBs' hAb hBb'

#print axioms markedKernelTraceBound
end YangMills.PurityGap
