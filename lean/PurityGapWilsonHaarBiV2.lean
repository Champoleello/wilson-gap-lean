import PurityGapWilsonNormalizeV2
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace YangMills.PurityGap

theorem publicHaar_rightInvariant (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : haar.IsMulRightInvariant := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  constructor
  intro b
  let f : g.image → g.image := fun x => x * b
  let ν := Measure.map f haar
  have hf : Measurable f := measurable_mul_const b
  letI : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  letI : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : ν.IsMulLeftInvariant := by
    constructor
    intro a
    change Measure.map (a * ·) (Measure.map f haar) = Measure.map f haar
    rw [Measure.map_map (measurable_const_mul a) hf]
    have hc : (a * ·) ∘ f = f ∘ (a * ·) := by
      funext x
      exact (mul_assoc a x b).symm
    rw [hc, ← Measure.map_map hf (measurable_const_mul a), map_mul_left_eq_self]
  have h := Measure.isMulLeftInvariant_eq_smul ν haar
  have hc := congrArg (fun m : Measure g.image => m univ) h
  have hc' : (Measure.haarScalarFactor ν haar : ℝ≥0∞) = 1 := by
    simpa [Measure.smul_apply] using hc.symm
  change ν = haar
  rw [h]
  change ((Measure.haarScalarFactor ν haar : ℝ≥0∞) • haar) = haar
  rw [hc', one_smul]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.publicHaar_rightInvariant
