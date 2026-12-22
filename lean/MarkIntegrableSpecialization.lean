import GenericCycleIntegrability
import MarkReadContOnly
open MeasureTheory
namespace YangMills.PurityGap
set_option maxHeartbeats 1500000
theorem markedProductIntegrable {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M] {σ : Type*}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (hr : ∀ j, Continuous fun z : CutArgs g L => read j z.1.1 z.1.2 z.2)
    (m : σ →₀ ℕ) : Integrable (complexMarkedRibbonProduct β (ribbonMonomial loc read m))
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar)) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (RibbonConfiguration g L) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (SpatialConfiguration g L) := Pi.opensMeasurableSpace
  let μ : Measure (SpatialConfiguration g L) := Measure.pi fun _ => haar
  let ν : Measure (RibbonConfiguration g L) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let f := fun (t : ZMod M) (z : CutArgs g L) => (balancedRibbonWeight β z.1.1 z.1.2 z.2 : ℂ) *
      ribbonMonomial loc read m t z.1.1 z.1.2 z.2
  exact finiteCycleIntegrable μ ν (fun t : ZMod M => t+1) f
    (markedLocalCont (g := g) (L := L) (M := M) β loc read hr m)
#print axioms markedProductIntegrable
end YangMills.PurityGap
