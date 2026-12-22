import PurityGapWilsonPhysicalSpaceV4
import PurityGapWilsonTraceV2

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

local instance wilsonGaussSubspace_complete : CompleteSpace (wilsonGaussSubspace (L := L) haar) :=
  (isClosed_wilsonGaussSubspace (L := L) haar).isComplete.completeSpace_coe

def wilsonPhysicalData : PositiveSpectralData (wilsonPhysicalTransfer (L := L) haar β hβ) :=
  compactSpectralData _ (wilsonPhysicalTransfer_compact haar β hβ)
    (wilsonPhysicalTransfer_symmetric haar β hβ) (wilsonPhysicalTransfer_pos haar β hβ)

theorem wilsonAmbientTrace_eq_physical (M : ℕ) (hM : 0 < M) :
    (∑' k, (ENNReal.ofReal ((wilsonTransferData (L := L) β hβ haar).value k))^M) =
      ∑' k, (ENNReal.ofReal ((wilsonPhysicalData (L := L) haar β hβ).value k))^M := by
  let D := wilsonTransferData (L := L) β hβ haar
  let E := wilsonPhysicalData (L := L) haar β hβ
  apply spectralPowerSumOfCounts D.value E.value M hM
  · intro r hr
    letI : Finite {i : (Σ j, D.J j) | i.1 = r} :=
      finite_coe_iff.mpr ((D.finiteAbove r hr).subset (fun _ h => le_of_eq h.symm))
    exact finite_coe_iff.mp
      (Finite.of_injective _ (selectedPositiveFiberEquiv (fun i : Σ j, D.J j => i.1) D.finiteAbove hr).injective)
  · intro r hr
    letI : Finite {i : (Σ j, E.J j) | i.1 = r} :=
      finite_coe_iff.mpr ((E.finiteAbove r hr).subset (fun _ h => le_of_eq h.symm))
    exact finite_coe_iff.mp
      (Finite.of_injective _ (selectedPositiveFiberEquiv (fun i : Σ j, E.J j => i.1) E.finiteAbove hr).injective)
  · intro r hr
    calc
      _ = Module.finrank ℝ (Module.End.eigenspace (wilsonTransferOp (L := L) β hβ haar).toLinearMap r) :=
        selectedPositiveMultiplicity _ (wilsonTransferOp_symmetric β haar hβ)
          D.B (fun i => i.1) D.eigen D.finiteAbove hr
      _ = Module.finrank ℝ (Module.End.eigenspace (wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r) :=
        wilsonPhysicalEigen_finrank haar β hβ r hr.ne'
      _ = _ := (selectedPositiveMultiplicity _ (wilsonPhysicalTransfer_symmetric haar β hβ)
        E.B (fun i => i.1) E.eigen E.finiteAbove hr).symm

theorem rectangularWilsonPartition_physicalSpectralTrace (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    ENNReal.ofReal (rectangularWilsonPartition g L M β haar) =
      ∑' k, (ENNReal.ofReal ((wilsonPhysicalData (L := L) haar β hβ).value k))^M :=
  (rectangularWilsonPartition_spectralTrace β hβ haar hM).trans
    (wilsonAmbientTrace_eq_physical haar β hβ M (by omega))

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonAmbientTrace_eq_physical
#print axioms YangMills.PurityGap.rectangularWilsonPartition_physicalSpectralTrace
