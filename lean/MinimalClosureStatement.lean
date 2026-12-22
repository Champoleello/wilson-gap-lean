import MinimalCutTrace

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
set_option trace.Elab.command true
set_option backward.isDefEq.respectTransparency false

private theorem finEquiv_val_local {N : ℕ} [NeZero N] (x : ZMod N) :
    ((ZMod.finEquiv N).symm x).val = x.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

section NativeProduct
open YM.Lattice YM.Extraction.Banks
open scoped Matrix.Norms.Frobenius
attribute [local instance] linkProb linkLeft linkRight
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar
local notation "J₀" => YM.Slice.heat (n := n) (G := g.core) a

open YM.Table.Pairing

private theorem mergeLastPower {A : Type*} [Monoid A] (F T H : A) (k t : ℕ) :
    threeFactorWord F T H k t * T^2 = threeFactorWord F T H k (t+2) := by
  simp only [threeFactorWord,pow_add,mul_assoc]

/-- Finite-cutoff input of the Cauchy estimate, in its external-arc order.
No normalized thermal estimate or continuum statement is used. -/
def NativeClosureProposition {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (Q W : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k t : ℕ)
    (hf : stemFits C Q N p 0 (m+1))
    (hv : stemFits C W N p (k : Per (C.side N p)) (l+1))
    (hPeriod : (m+1)+k+(l+1)+(t+2)=(C.side N p).val)
    (hβ : 0 ≤ C.beta N p)
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar)) : Prop :=
    let n := C.side N p
    let β := C.beta N p
    let Tg : GaussOp g n := physicalTransferC (L := n.val) g.core.probHaar β
    let Z := rectangularWilsonPartition g n.val n.val β g.core.probHaar
    0 < Z ∧ ∃ F H : YM.Slice.Brick a g.core n,
      F.width = m+1 ∧ H.width = l+1 ∧ stem C Q N p = F.value 0 ∧ stem C W N p = H.value (k : Per n) ∧
      let U : GaussOp g n := threeFactorWord (slabG F β).adjoint Tg (slabG H β) k (t+2)
      Summable (fun i => ‖⟪b i, U (b i)⟫_ℂ‖) ∧
      YM.Extraction.Order.smears C N p (tied Q.v W.v a) (withOther Q W) =
        Z⁻¹ • (∑' i, ⟪b i,U (b i)⟫_ℂ)
end NativeProduct
end YangMills.PurityGap.Packet4.OrderedWord
