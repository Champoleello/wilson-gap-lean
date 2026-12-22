import CompactRestCut
open MeasureTheory
namespace YangMills.PurityGap

theorem finiteCycleIntegrable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (succ : I → I) (K : I → (X × X) × Y → ℂ) (hk : ∀ i, Continuous (K i)) :
    Integrable (fun z : (I → X) × (I → Y) => ∏ i, K i ((z.1 i,z.1 (succ i)),z.2 i))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) := by
  letI : Countable I := Finite.to_countable
  letI : OpensMeasurableSpace (I → X) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (I → Y) := Pi.opensMeasurableSpace
  apply cutIntegrable
  apply continuous_finsetProd _
  intro t _
  exact (hk t).comp ((((continuous_apply t).comp continuous_fst).prodMk
       ((continuous_apply (succ t)).comp continuous_fst)).prodMk
       ((continuous_apply t).comp continuous_snd))
#print axioms finiteCycleIntegrable
end YangMills.PurityGap
