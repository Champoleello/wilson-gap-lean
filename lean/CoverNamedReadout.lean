import CoverStages
import AssembleCluster

noncomputable section
namespace YangMills.PurityGap.Packet5.CoverCutover
open YM YM.Lattice YM.Extraction.Banks YM.Extraction.ComposedMark YM.Extraction.PeriodicCut
open YM.Extraction.MovingTest
open YangMills.PurityGap.Packet4.OrderedWord
open YangMills.PurityGap.Packet4.PhysicalDiagonal YangMills.PurityGap.Packet4.MarkedGauge YMThermalHS MeasureTheory Set
open scoped Matrix.Norms.Frobenius BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option Elab.async false
attribute [local instance] YangMills.PurityGap.Packet4.OrderedWord.linkProb
  YangMills.PurityGap.Packet4.OrderedWord.linkLeft YangMills.PurityGap.Packet4.OrderedWord.linkRight
variable {g : GaugeGroup} {a : Axis} {ι : Type*} (C : Family g.core) (N p : ℕ)

local notation "M" => (C.side N p).val
local notation "V" => gaugeSector (L := M) g.core.probHaar

/-- Consume the geometry on the very row at which the basis and the Wilson
normalization are supplied. The actual chronological K_n brick is unchanged. -/
theorem named_readout (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (H : C.Makes) (B : Slice.Brick a g.core (C.side N p))
    (Hr : YM.Extraction.CoverCutover.Row C Q N p L d n q hL B)
    (b : HilbertBasis ι ℂ V) (lam : ℝ) (hp : 0 < lam) :
    let A := K Q L d n q hL
    let W := actualBrick C N p d n q B
    (∃ t : ℕ, 2*W.width+(t+2)=M) ∧
    ClusterReadout C N p A W b lam ∧
    YM.Extraction.Order.smears C N p A.v A.f =
        ∑ j : Fin 3, coefficients q j * pairedRead C N p Q (delayed Q (delays d n j)) := by
  obtain ⟨hf,_,hK,_,_,hExt,ht,hEq,hβ⟩ := Hr
  refine ⟨ht,?_,fixedMean_is_threeReads C Q L d n q hL hf H hK⟩
  exact assembledClusterReadout C N p (K Q L d n q hL) (actualBrick C N p d n q B)
    b lam hp H hK (mark_supported C Q L d n q hL hf) hExt hEq hβ

end YangMills.PurityGap.Packet5.CoverCutover
#print axioms YangMills.PurityGap.Packet5.CoverCutover.named_readout
