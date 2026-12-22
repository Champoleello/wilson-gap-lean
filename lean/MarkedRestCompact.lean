import MarkedRestKernel
import MarkedCompactIntegral

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem continuous_restoreMarkedSlice (p : ι) :
    Continuous (fun z : ({t : ι // t ≠ p} → X) × X => restoreMarkedSlice p z.1 z.2) := by
  apply continuous_pi
  intro t
  by_cases h : t ≠ p
  · simpa [restoreMarkedSlice, h, Function.comp_def] using (continuous_apply (⟨t,h⟩ : {t : ι // t ≠ p})).comp continuous_fst
  · simpa [restoreMarkedSlice, h, Function.comp_def] using
      (continuous_snd : Continuous (fun z : ({t : ι // t ≠ p} → X) × X => z.2))

theorem continuous_restoreMarkedEndpoints (p : ι) (q : {t : ι // t ≠ p}) :
    Continuous (fun z : (X × X) × (markedInterior p q → X) =>
      restoreMarkedEndpoints p q z.2 z.1.1 z.1.2) := by
  exact (continuous_restoreMarkedSlice p).comp
    (((continuous_restoreMarkedSlice q).comp
      (continuous_snd.prodMk continuous_fst.snd)).prodMk continuous_fst.fst)

theorem markedRestKernelContinuous (p : ι) (q : {t : ι // t ≠ p})
    (R : (ι → X) → ℂ) (hR : Continuous R) :
    Continuous (fun z : X × X => markedRestKernel μ p q R z.1 z.2) := by
  letI : Countable (markedInterior p q) := Finite.to_countable
  letI : OpensMeasurableSpace (markedInterior p q → X) := Pi.opensMeasurableSpace
  exact markedCompactIntegralContinuous _ _ (hR.comp (continuous_restoreMarkedEndpoints p q))

#print axioms markedRestKernelContinuous
end YangMills.PurityGap
