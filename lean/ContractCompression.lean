import ClosureAlgebra
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
open YM.Lattice YM.Extraction.Banks
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linkProb linkLeft linkRight
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}

def ExternalTransfer (g : GaugeGroup) (n : Side) (β : ℝ) : GaussOp g n :=
  physicalTransferC (L := n.val) g.core.probHaar β
def ExternalRow (g : GaugeGroup) {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) : GaussOp g n :=
  compress (gaugeSector (L := n.val) g.core.probHaar)
    (cutRowOperator (wilsonSpatialHaar (L := n.val) g.core.probHaar)
      (rightKernel (g := g) (a := a) (n := n) F H β k t))
def ExternalWord (g : GaugeGroup) {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) : GaussOp g n :=
  threeFactorWord (slabG (g := g) F β).adjoint (ExternalTransfer g n β)
    (slabG (g := g) H β) k (t+2)

theorem compressedExternal {g : GaugeGroup} {a : YM.Axis}
    (C : YM.Family g.core) (N p : ℕ) (Q W : YM.Table.PastTest C.book a) (makes : C.Makes)
    (F H : YM.Slice.Brick a g.core (C.side N p)) (k t : ℕ)
    (hf : F.width < (C.side N p).val) (hh : H.width < (C.side N p).val)
    (hF : stem C Q N p = F.value 0) (hH : stem C W N p = H.value (k : Per (C.side N p)))
    (β : ℝ) (hβ : 0 ≤ β) :
    ExternalRow g F H β k t * (ExternalTransfer g (C.side N p) β)^2 =
      ExternalWord g F H β k t := by
  let n := C.side N p
  let T := ExternalTransfer g n β
  have he := nativeRight_physical (g := g) (a := a) C N p Q W makes F H
    0 (k : Per n) hf hh hF hH β hβ k t
  exact (congrArg (fun A : GaussOp g n => A * T^2) he).trans
    (mergeLastPowerTyped (slabG (g := g) F β).adjoint T (slabG (g := g) H β) k t)

#print axioms compressedExternal
end YangMills.PurityGap.Packet4.OrderedWord
