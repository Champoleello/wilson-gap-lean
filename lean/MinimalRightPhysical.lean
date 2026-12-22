import MinimalRightRowTyped

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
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
local instance cauchyProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance cauchyLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance cauchyRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar
local notation "J₀" => YM.Slice.heat (n := n) (G := g.core) a


abbrev GaussOp (g : GaugeGroup) (n : Side) :=
  gaugeSector (L := n.val) g.core.probHaar →L[ℂ] gaugeSector (L := n.val) g.core.probHaar

theorem nativeRight_physical {g : GaugeGroup} {a : YM.Axis}
    (C : YM.Family g.core) (N p : ℕ) (Q W : YM.Table.PastTest C.book a) (makes : C.Makes)
    (F H : YM.Slice.Brick a g.core (C.side N p)) (b d : Per (C.side N p))
    (hf : F.width < (C.side N p).val) (hh : H.width < (C.side N p).val)
    (hF : stem C Q N p = F.value b) (hH : stem C W N p = H.value d)
    (β : ℝ) (hβ : 0 ≤ β) (k t : ℕ) :
    let n := C.side N p
    let V := gaugeSector (L := n.val) g.core.probHaar
    let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
    let T : GaussOp g n := physicalTransferC (L := n.val) g.core.probHaar β
    Eq (α := GaussOp g n) (compress V (cutRowOperator μ (rightKernel F H β k t)))
      (threeFactorWord (slabG F β).adjoint T (slabG H β) k t) := by
  dsimp only
  let n := C.side N p
  let V := gaugeSector (L := n.val) g.core.probHaar
  let T : PubOp g n := cleanTransfer (L := n.val) g.core.probHaar β
  let F' : PubOp g n := (slabC F β).adjoint
  let H' : PubOp g n := slabC H β
  have h1 := (slab_support C N p Q makes F b hf hF β).2
  have h2 := (slab_support C N p W makes H d hh hH β).1
  have hT := (supported_of_PRP g.core.probHaar T (clean_PRP (L := n.val) g.core.probHaar β hβ)).1
  have h0 := congrArg (compress V) (nativeRight_row F H β k t)
  have he : compress V (threeFactorWord F' T H' k t) =
      threeFactorWord (compress V F') (compress V T) (compress V H') k t :=
    compress_word V F' T H' (fun x => h1 x) (fun x => hT x) (fun x => h2 x) k t
  have ha : compress V F' = (slabG F β).adjoint := compress_adjoint V (slabC F β)
  exact h0.trans (he.trans (congrArg (fun A : GaussOp g n =>
    threeFactorWord A (compress V T) (compress V H') k t) ha))

#print axioms nativeRight_physical

end NativeProduct
end YangMills.PurityGap.Packet4.OrderedWord
