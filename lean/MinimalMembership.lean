import GaussOrderedWord
import WordGemini

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option trace.Elab.command true
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

private theorem finEquiv_val_local {N : ℕ} [NeZero N] (x : ZMod N) :
    ((ZMod.finEquiv N).symm x).val = x.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

section NativeProduct
open YM.Lattice YM.Extraction.Banks
open scoped Matrix.Norms.Frobenius
local instance productProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance productLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance productRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar
local notation "J₀" => YM.Slice.heat (n := n) (G := g.core) a

abbrev LeafK (g : GaugeGroup) (a : YM.Axis) (n : Side) := YM.TimeKernel.K (YM.Slice.Leaf g.core a n)

def transportedLeaf (g : GaugeGroup) (a : YM.Axis) (n : Side) (f : LeafK g a n) :
    WilsonSlice g n.val × WilsonSlice g n.val → ℂ :=
  fun z => f ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2)

theorem nativeMemberContinuous (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k r : ℕ)
    (j : LeafK g a n) (hj : j ∈ nativeWord F H β k r) :
    Continuous (transportedLeaf g a n j) := by
  let w := nativeWord F H β k r
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
  let e := ZMod.finEquiv w.length
  have hc := NativeWords.nativeWordContinuousPublic F H β k r (e i)
  change Continuous (transportedLeaf g a n (w.get (e.symm (e i)))) at hc
  have he : w.get (e.symm (e i)) = j := (congrArg w.get (e.symm_apply_apply i)).trans hi
  exact (congrArg (fun f : LeafK g a n => Continuous (transportedLeaf g a n f)) he).mp hc

end NativeProduct
#print axioms nativeMemberContinuous
end YangMills.PurityGap.Packet4.OrderedWord
