import MarkedRestCompact
import MarkedCleanArcIntegration

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

theorem cutIntegrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : X → ℂ} (h : Continuous F) : Integrable F μ := by
  obtain ⟨b, hb, hF⟩ := markedCompactNormBound F h
  exact (integrable_const b).mono' h.aestronglyMeasurable (Filter.Eventually.of_forall hF)

variable {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [FirstCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Compactness discharges all four Fubini hypotheses in the ordered endpoint contraction. -/
theorem compactRestCut (p : I) (q : {t : I // t ≠ p}) (R : (I → X) → ℂ)
    (C : X × X → ℂ) (hR : Continuous R) (hC : Continuous C) :
    (∫ x : I → X, R x * C (x q.val,x p) ∂Measure.pi (fun _ => μ)) =
      ∫ z : X × X, markedRestKernel μ p q R z.1 z.2 * C (z.2,z.1) ∂μ.prod μ := by
  letI : Countable {t : I // t ≠ p} := Finite.to_countable
  letI : Countable (markedInterior p q) := Finite.to_countable
  letI : OpensMeasurableSpace ({t : I // t ≠ p} → X) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (markedInterior p q → X) := Pi.opensMeasurableSpace
  let G := fun z : (X × X) × (markedInterior p q → X) =>
    R (restoreMarkedEndpoints p q z.2 z.1.1 z.1.2) * C (z.1.2,z.1.1)
  have hg : Continuous G := (hR.comp (continuous_restoreMarkedEndpoints p q)).mul
    (hC.comp (continuous_fst.snd.prodMk continuous_fst.fst))
  apply markedRestKernelFubini
  · exact cutIntegrable _ ((hR.comp (continuous_restoreMarkedSlice p)).mul
      (hC.comp (((continuous_apply q).comp continuous_fst).prodMk continuous_snd)))
  · apply cutIntegrable
    exact markedCompactIntegralContinuous μ
      (fun z : ((markedInterior p q → X) × X) × X => G ((z.2,z.1.2),z.1.1))
      (hg.comp ((continuous_snd.prodMk continuous_fst.snd).prodMk continuous_fst.fst))
  · exact cutIntegrable _ (hg.comp (continuous_snd.prodMk continuous_fst))
  · intro x
    exact cutIntegrable _ (hg.comp (continuous_id.prodMk continuous_const))

#print axioms compactRestCut
end YangMills.PurityGap
