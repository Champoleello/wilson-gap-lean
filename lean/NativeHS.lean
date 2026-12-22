import OperatorHS
import ContractCompression
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge YMThermalHS
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
attribute [local instance] linkProb linkLeft linkRight
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def normalizedClusterR {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ) (lam : ℝ) :
    GaussOp g (C.side N p) :=
  ((lam⁻¹ : ℝ) : ℂ) • ExternalTransfer g (C.side N p) (C.beta N p)

def normalizedClusterX {g : GaugeGroup} {a : YM.Axis} (C : YM.Family g.core) (N p : ℕ)
    (B : YM.Slice.Brick a g.core (C.side N p)) (lam : ℝ) :
    GaussOp g (C.side N p) :=
  (((lam ^ B.width)⁻¹ : ℝ) : ℂ) • (slabG (g := g) B (C.beta N p))

/-- Readout interface for the WHOLE shifted positive cluster A.
The two exact tour identities are INPUTS, not conclusions of the projection.
The doubled test uses the very same A and the product B† B, not two unrelated bricks. -/
structure ClusterReadout {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (A : YM.Table.PastTest C.book a)
    (B : YM.Slice.Brick a g.core (C.side N p))
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar))
    (lam : ℝ) : Prop where
  pos : 0 < lam
  width_pos : 0 < B.width
  fit : 2*B.width+2 ≤ (C.side N p).val
  realizes : stem C A N p = B.value 0
  partition : rectangularWilsonPartition g (C.side N p).val (C.side N p).val (C.beta N p)
    g.core.probHaar = lam ^ (C.side N p).val * (diagTrace b ((normalizedClusterR C N p lam)^(C.side N p).val)).re
  mean :
    let R := normalizedClusterR C N p lam
    let X := normalizedClusterX C N p B lam
    let M := (C.side N p).val
    YM.Extraction.Order.smears C N p A.v A.f =
      diagTrace b (X * R^(M-B.width)) / ((diagTrace b (R^M)).re : ℂ)
  gram :
    let R := normalizedClusterR C N p lam
    let X := normalizedClusterX C N p B lam
    let M := (C.side N p).val
    YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A) =
      diagTrace b (X.adjoint * X * R^(M-2*B.width)) / ((diagTrace b (R^M)).re : ℂ)

private theorem moveReads {z : ℝ} {m gram c d n : ℂ}
    (hm : m = n / (z : ℂ)) (hg : gram = d / (z : ℂ))
    (h : ‖n / (z : ℂ) - c‖ ^ 2 ≤ (z-1) * (d.re / z - ‖n / (z : ℂ)‖ ^ 2)) :
    ‖m-c‖ ^ 2 ≤ (z-1) * (gram.re - ‖m‖ ^ 2) := by
  rw [hm, hg, Complex.div_ofReal_re]
  exact h

theorem nativeClusterProjection {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (A : YM.Table.PastTest C.book a)
    (B : YM.Slice.Brick a g.core (C.side N p))
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar))
    (o : ι) (lam : ℝ) (readout : ClusterReadout C N p A B b lam)
    (r : ι → ℝ) (eig : ∀ i, normalizedClusterR C N p lam (b i) = (r i : ℂ) • b i)
    (contract : ∀ i, r i ∈ Set.Icc 0 1) (vacuum : r o = 1)
    (hs : Summable (fun i => r i ^ 2)) :
    let z := (diagTrace b ((normalizedClusterR C N p lam) ^ (C.side N p).val)).re
    let m := YM.Extraction.Order.smears C N p A.v A.f
    let G := (YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A)).re
    let c := ⟪b o,normalizedClusterX C N p B lam (b o)⟫_ℂ
    ‖m-c‖ ^ 2 ≤ (z-1) * (G - ‖m‖ ^ 2) := by
  exact moveReads (z := (diagTrace b ((normalizedClusterR C N p lam) ^ (C.side N p).val)).re)
    readout.mean readout.gram
    (operatorProjection b o (normalizedClusterR C N p lam) (normalizedClusterX C N p B lam)
      r eig contract vacuum hs (C.side N p).val B.width readout.fit)
#print axioms nativeClusterProjection
end YangMills.PurityGap.Packet4.OrderedWord
