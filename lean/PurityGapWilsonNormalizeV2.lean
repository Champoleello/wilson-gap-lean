import PurityGapWilsonPhysicalTraceV2
import PurityGapScalar
import McircleRectMatch

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace YangMills.PurityGap

theorem rectangularWilsonPartition_pos (g : GaugeGroup) (L M : ℕ) [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    0 < rectangularWilsonPartition g L M β haar := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (RectSite L M × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (RectLinks g.image L M) := Pi.opensMeasurableSpace
  have hc : Continuous (rectangularWilsonEnergy (g := g) (L := L) (M := M)) := by
    unfold rectangularWilsonEnergy
    apply continuous_finsetSum _
    intro p _
    change Continuous (fun U : RectLinks g.image L M =>
      pubDefect g (rectPlaquette U p.1 p.2.val.1 p.2.val.2))
    apply (continuous_pubDefect g).comp
    unfold rectPlaquette
    fun_prop
  let μ : Measure (RectLinks g.image L M) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : RectSite L M × Fin 4 => haar))
  letI : NeZero μ := ⟨fun h => by
    have hu := measure_univ (μ := μ)
    rw [h] at hu
    simp at hu⟩
  change 0 < ∫ U, Real.exp (-β * rectangularWilsonEnergy U) ∂μ
  apply integral_exp_pos
  exact (Real.continuous_exp.comp (hc.const_mul (-β))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem paddedEigenvalue_nonnegative {I : Type*} (e : I → ℝ)
    (hf : ∀ t > 0, {i | t ≤ e i}.Finite) (n : ℕ) : 0 ≤ paddedEigenvalue e hf n := by
  unfold paddedEigenvalue
  cases h : nextPositive e hf (selectedThrough e hf n) with
  | none => exact le_rfl
  | some i => exact (nextPositive_some e hf h).2.1.le

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def physicalLambda (n : ℕ) : ℝ := (wilsonPhysicalData (L := L) haar β hβ).value n

theorem physicalLambda_nonneg (n : ℕ) : 0 ≤ physicalLambda (L := L) haar β hβ n :=
  paddedEigenvalue_nonnegative _ _ n

theorem physicalLambda_antitone : Antitone (physicalLambda (L := L) haar β hβ) :=
  paddedEigenvalue_antitone _ _

theorem realPhysicalPowerSum (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    Summable (fun n => (physicalLambda (L := L) haar β hβ n)^M) ∧
      (∑' n, (physicalLambda (L := L) haar β hβ n)^M) =
        rectangularWilsonPartition g L M β haar := by
  let f : ℕ → ℝ≥0∞ := fun n => (ENNReal.ofReal (physicalLambda (L := L) haar β hβ n))^M
  have ht : (∑' n, f n) = ENNReal.ofReal (rectangularWilsonPartition g L M β haar) :=
    (rectangularWilsonPartition_physicalSpectralTrace haar β hβ M hM).symm
  have hf (n : ℕ) : (f n).toReal = (physicalLambda (L := L) haar β hβ n)^M := by
    rw [show f n = _ from rfl, ENNReal.toReal_pow, ENNReal.toReal_ofReal (physicalLambda_nonneg haar β hβ n)]
  have hfin : (∑' n, f n) ≠ ⊤ := by rw [ht]; exact ENNReal.ofReal_ne_top
  constructor
  · simpa only [hf] using ENNReal.summable_toReal hfin
  · simp_rw [← hf]
    rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hfin (ENNReal.le_tsum n)), ht]
    exact ENNReal.toReal_ofReal (rectangularWilsonPartition_pos g L M β haar).le

theorem physicalLambda_zero_pos : 0 < physicalLambda (L := L) haar β hβ 0 := by
  by_contra! h
  have hzero (n : ℕ) : physicalLambda (L := L) haar β hβ n = 0 :=
    le_antisymm ((physicalLambda_antitone (L := L) haar β hβ (Nat.zero_le n)).trans h)
      (physicalLambda_nonneg haar β hβ n)
  have he := (realPhysicalPowerSum (L := L) haar β hβ 2 le_rfl).2
  simp_rw [hzero] at he
  simp at he
  linarith [rectangularWilsonPartition_pos g L 2 β haar]

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.rectangularWilsonPartition_pos
#print axioms YangMills.PurityGap.realPhysicalPowerSum
#print axioms YangMills.PurityGap.physicalLambda_zero_pos
