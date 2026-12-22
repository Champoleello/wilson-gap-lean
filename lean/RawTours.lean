import ContractCable
import OperatorHS
import ContactTour

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Function PhysicalDiagonal MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] linkProb linkLeft linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar

private theorem flip2 {X : Type*} (K : YM.TimeKernel.K X) :
    YM.TimeKernel.op (YM.TimeKernel.op K) = K := by
  funext x y; simp [YM.TimeKernel.op]

private theorem rawCompress (F H : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β)
    (k t : ℕ) (hF : ∀ x : Vn, (slabC (g := g) F β).adjoint x ∈ Vn)
    (hH : ∀ x : Vn, slabC (g := g) H β x ∈ Vn) :
    ExternalRow g F H β k t * (ExternalTransfer g n β)^2 = ExternalWord g F H β k t := by
  let T : PubOp g n := cleanTransfer (L := n.val) g.core.probHaar β
  have ht := (supported_of_PRP g.core.probHaar T (clean_PRP (L := n.val) g.core.probHaar β hβ)).1
  have h0 := congrArg (compress Vn) (nativeRight_row (g := g) (a := a) F H β k t)
  have he := compress_word Vn (slabC (g := g) F β).adjoint T (slabC (g := g) H β) hF (fun x => ht x) hH k t
  have ha := compress_adjoint Vn (slabC (g := g) F β)
  have hw : ExternalRow g F H β k t = threeFactorWord (slabG (g := g) F β).adjoint (ExternalTransfer g n β) (slabG (g := g) H β) k t :=
    h0.trans (he.trans (congrArg (fun A : GaussOp g n =>
       threeFactorWord A (compress Vn T) (slabG (g := g) H β) k t) ha))
  exact (congrArg (fun A : GaussOp g n => A * (ExternalTransfer g n β)^2) hw).trans
    (mergeLastPowerTyped _ _ _ k t)

private theorem reflectAdj (F : YM.Slice.Brick a g.core n) (β : ℝ) :
    (slabC (g := g) F.reflect β).adjoint = slabC (g := g) F β := by
  have h := slabFlip (g := g) F.reflect β
  rw [YM.Slice.Brick.reflect_pulse,flip2] at h
  exact h.symm

private theorem stepC (β : ℝ) :
    slabC (g := g) (YM.Slice.Brick.step a g.core n) β =
      cleanTransfer (L := n.val) g.core.probHaar β := by
  change rowOf μn (leafPublic g a n) ((YM.Slice.Brick.step a g.core n).pulse β) = _
  rw [YM.Slice.Brick.step_pulse]
  exact cleanRow β

private theorem scalarWord {A : Type*} [Monoid A] (B T : A) (t : ℕ) :
   threeFactorWord B T T 0 (t+2) = B * T^(t+3) := by
  simp only [threeFactorWord,pow_zero,mul_one,mul_assoc,← pow_succ']

/-- A single mark followed by (t+3) clean steps, with trace on the physical sector. -/
theorem oneMarkRaw (B : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β)
    (t : ℕ) (b : HilbertBasis ι ℂ Vn)
    (support : ∀ x : Vn, slabC (g := g) B β x ∈ Vn) :
    YM.TimeKernel.closed (YM.Slice.trans n g.core a)
      (B.pulse β :: List.replicate (t+3) (YM.Slice.heat a β)) =
      diagTrace b (slabG (g := g) B β * (ExternalTransfer g n β)^(t+3)) := by
  let H := YM.Slice.Brick.step a g.core n
  let T := ExternalTransfer g n β
  have hf : ∀ x : Vn, (slabC (g := g) B.reflect β).adjoint x ∈ Vn := by rwa [reflectAdj]
  have hc := (supported_of_PRP g.core.probHaar (cleanTransfer (L := n.val) g.core.probHaar β)
    (clean_PRP (L := n.val) g.core.probHaar β hβ)).1
  have hh : ∀ x : Vn, slabC (g := g) H β x ∈ Vn := by
    dsimp only [H]; rw [stepC]; exact fun x => hc x
  have hcut := rawCompress B.reflect H β hβ 0 t hf hh
  have h := (externalRawTrace (g := g) (a := a) B.reflect H β hβ 0 t b hcut).2
  have hcycle : CableCycle g B.reflect H β 0 t = YM.TimeKernel.closed (YM.Slice.trans n g.core a)
      (B.pulse β :: List.replicate (t+3) (YM.Slice.heat a β)) := by
    simp [CableCycle,nativeWord,H,flip2,List.replicate_succ]
  have hA : (slabG (g := g) B.reflect β).adjoint = slabG (g := g) B β := by
    exact (compress_adjoint Vn (slabC (g := g) B.reflect β)).symm.trans (congrArg (compress Vn) (reflectAdj B β))
  have hB : slabG (g := g) H β = T := congrArg (compress Vn) (stepC (g := g) (a := a) (n := n) β)
  have hw : ExternalWord g B.reflect H β 0 t = slabG (g := g) B β * T^(t+3) := by
    change threeFactorWord _ T _ 0 (t+2) = _
    rw [hA,hB,scalarWord]
  exact hcycle.symm.trans (h.trans (congrArg (diagTrace b) hw))

/-- Same brick on both sides; no independent witness to identify. -/
theorem contactRaw (C : YM.Family g.core) (N p : ℕ) (A : YM.Table.PastTest C.book a)
    (B : YM.Slice.Brick a g.core (C.side N p))
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar))
    (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (realizes : stem C A N p = B.value 0) (t : ℕ) (hβ : 0 ≤ C.beta N p)
    (fit : 2*B.width+(t+2) = (C.side N p).val) :
    (YM.Wilson.partition g.core (C.side N p) (C.beta N p) : ℂ) *
      YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A) =
      diagTrace b ((slabG (g := g) B (C.beta N p)).adjoint * slabG (g := g) B (C.beta N p) *
               (ExternalTransfer g (C.side N p) (C.beta N p))^(t+2)) := by
  let β := C.beta N p
  have hw : B.width < (C.side N p).val := by omega
  have hc := compressedExternal (g := g) C N p A A makes B B 0 t hw hw realizes (by simpa using realizes) β hβ
  have h := (externalRawTrace (g := g) B B β hβ 0 t b hc).2
  have hs0 := RecoveredTour.contactTour C A B makes hq hs realizes (t+2) fit
  exact hs0.trans (by simpa [CableCycle,nativeWord,ExternalWord,threeFactorWord,diagTrace] using h)

#print axioms oneMarkRaw
#print axioms contactRaw
end YangMills.PurityGap.Packet4.OrderedWord
