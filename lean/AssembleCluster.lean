import NativeHS
import RawTours
import NormBridge
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Function PhysicalDiagonal MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] linkProb linkLeft linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar

private theorem rawPart (a : YM.Axis) (β : ℝ) (hβ : 0 ≤ β) (M : ℕ) (hM : M+4=n.val)
    (b : HilbertBasis ι ℂ Vn) :
    (YM.Wilson.partition g.core n β : ℂ) = diagTrace b ((ExternalTransfer g n β)^n.val) := by
  let H := YM.Slice.Brick.step a g.core n
  let T := ExternalTransfer g n β
  have hc := (supported_of_PRP g.core.probHaar (cleanTransfer (L := n.val) g.core.probHaar β)
    (clean_PRP (L := n.val) g.core.probHaar β hβ)).1
  have hC : slabC (g := g) H β = cleanTransfer (L := n.val) g.core.probHaar β := by
    change rowOf _ (leafPublic g a n) ((YM.Slice.Brick.step a g.core n).pulse β) = _
    rw [YM.Slice.Brick.step_pulse]; exact cleanRow β
  have hh : ∀ x : Vn, slabC (g := g) H β x ∈ Vn := by rw [hC]; exact fun x => hc x
  have hcut := oneMarkRaw (g := g) (a := a) (n := n) H β hβ M b hh
  have hp := YM.Slice.Time.partition_seen (a := a) (G := g.core) (n := n) β
  have hmain : H.pulse β :: List.replicate (M+3) (YM.Slice.heat a β) =
      List.replicate n.val (YM.Slice.heat (n := n) (G := g.core) a β) := by
    let J := YM.Slice.heat (n := n) (G := g.core) a β
    exact (congrArg (fun u => u :: List.replicate (M+3) J) (YM.Slice.Brick.step_pulse β)).trans
      ((List.replicate_succ (n := M+3) (a := J)).symm.trans (congrArg (fun k : ℕ => List.replicate k J) hM))
  have hG : slabG (g := g) H β = T := congrArg (compress Vn) hC
  have ht : slabG (g := g) H β * T^(M+3) = T^n.val :=
    (congrArg (fun A : GaussOp g n => A * T^(M+3)) hG).trans
      ((pow_succ' T (M+3)).symm.trans (congrArg (fun k : ℕ => T^k) hM))
  have hl := congrArg (YM.TimeKernel.closed (YM.Slice.trans n g.core a)) hmain
  exact hp.symm.trans (hl.symm.trans (hcut.trans (congrArg (diagTrace b) ht)))

/-- Raw source data are the native past test and the single actual brick.
    No partition, first moment, Gram readout or spectral/continuum estimate is assumed. -/
theorem assembledClusterReadout (C : YM.Family g.core) (N p : ℕ) (A : YM.Table.PastTest C.book a)
    (B : YM.Slice.Brick a g.core (C.side N p))
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar))
    (lam : ℝ) (hp : 0<lam) (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (hw : 2*B.width+2 ≤ (C.side N p).val)
    (realizes : stem C A N p = B.value 0) (hβ : 0 ≤ C.beta N p) :
    ClusterReadout (g := g) (a := a) (ι := ι) C N p A B b lam := by
  let n := C.side N p
  let M := n.val
  let w := B.width
  let β := C.beta N p
  let T := ExternalTransfer g n β
  let S := slabG (g := g) B β
  let Z := TorusZ g n β
  let m := YM.Extraction.Order.smears C N p A.v A.f
  let gram := YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A)
  have wp : 0 < w := B.width_pos
  have fit : 2*w+2 ≤ M := hw
  have pEq : M-4+4 = M := by omega
  have mEq : M-w-3+3 = M-w := by omega
  have gEq : M-2*w-2+2 = M-2*w := by omega
  have zEq : (Z:ℂ) = (YM.Wilson.partition g.core n β : ℂ) := congrArg (fun u : ℝ => (u:ℂ)) (torusZ_id g n β)
  have part := zEq.trans (rawPart (g := g) (n := n) (ι := ι) a β hβ (M-4) pEq b)
  have support := (slab_support (g := g) (a := a) C N p A makes B 0 (show B.width < (C.side N p).val from by omega) realizes β).1
  have single := RecoveredTour.singleTour C A B (N := N) (p := p) realizes (M-w)
    (show B.width+(M-w)=(C.side N p).val from by change w+(M-w)=M; omega)
  have h1 := oneMarkRaw (g := g) B β hβ (M-w-3) b (fun x => support x)
  have h1n := (congrArg (fun q : ℕ =>
    YM.TimeKernel.closed (YM.Slice.trans n g.core a)
      (B.pulse β :: List.replicate q (YM.Slice.heat a β)) = diagTrace b (S*T^q)) mEq).mp h1
  have rawMean : (Z:ℂ)*m = diagTrace b (S*T^(M-w)) :=
    (congrArg (fun z : ℂ => z*m) zEq).trans (single.trans h1n)
  have h2 := contactRaw (g := g) (a := a) (ι := ι) C N p A B b makes hq hs realizes (M-2*w-2) hβ
    (show 2*B.width+(M-2*w-2+2)=(C.side N p).val from by change 2*w+_=M; omega)
  have h2n := (congrArg (fun q : ℕ =>
      (YM.Wilson.partition g.core n β : ℂ)*gram = diagTrace b (S.adjoint*S*T^q)) gEq).mp h2
  have rawGram : (Z:ℂ)*gram = diagTrace b (S.adjoint*S*T^(M-2*w)) :=
    (congrArg (fun z : ℂ => z*gram) zEq).trans h2n
  obtain ⟨pR,mR,gR⟩ := Recovery.normalizeThree (E := ↥(gaugeSector (L := n.val) g.core.probHaar)) (ι := ι) b S T lam Z M w fit hp (torusZ_pos g n β) m gram part rawMean rawGram
  exact ⟨hp,B.width_pos,hw,realizes,pR,mR,gR⟩

/-- The brick itself may be selected from a strict fit of the token supports. -/
theorem existsClusterReadoutOfFit (C : YM.Family g.core) (N p : ℕ) (A : YM.Table.PastTest C.book a)
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar))
    (lam : ℝ) (hp : 0<lam) (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (w : ℕ) (fits : stemFits C A N p 0 (w+1)) (hw : 2*(w+1)+2 ≤ (C.side N p).val)
    (hβ : 0 ≤ C.beta N p) :
    ∃ B : YM.Slice.Brick a g.core (C.side N p),
      B.width=w+1 ∧ ClusterReadout (g := g) (a := a) (ι := ι) C N p A B b lam := by
  obtain ⟨B,hB,hA⟩ := stemFits_brick C A 0 w fits (by omega)
  exact ⟨B,hB,assembledClusterReadout (g := g) (a := a) (ι := ι) C N p A B b lam hp makes hq hs (hB.symm ▸ hw) hA hβ⟩
#print axioms existsClusterReadoutOfFit
#print axioms assembledClusterReadout
end YangMills.PurityGap.Packet4.OrderedWord
