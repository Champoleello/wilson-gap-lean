import GaussPhysicalDiagonal
noncomputable section
namespace YangMills.PurityGap.Packet4.NativeWords
open MeasureTheory
open YM.Lattice
open scoped Matrix.Norms.Frobenius
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
theorem nativeWordContinuousPublic {g : GaugeGroup} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k r : ℕ) :
    let w := nativeWord F H β k r
    let K := compressedFamily (leafPublic g a n) w
    ∀ t, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => K t z.1 z.2) := by
  dsimp only
  intro t
  let w := nativeWord F H β k r
  let i := (ZMod.finEquiv w.length).symm t
  have hm : w.get i ∈ w := List.get_mem w i
  have hF : Continuous (Function.uncurry (F.reflect.pulse β)) := YM.Slice.testB_cont β F.reflect.symbol F.reflect.reads
  have hF' : Continuous (Function.uncurry (YM.TimeKernel.op (F.pulse β))) := by simpa only [YM.Slice.Brick.reflect_pulse] using hF
  have hH : Continuous (Function.uncurry (H.pulse β)) := YM.Slice.testB_cont β H.symbol H.reads
  have ht : Continuous (Function.uncurry (YM.Slice.heat (n := n) (G := g.core) a β)) := YM.Slice.heat_cont a β
  have hmem : ∀ f ∈ w, Continuous (Function.uncurry f) := by
    intro f hf
    have hc : f = YM.TimeKernel.op (F.pulse β) ∨ f = H.pulse β ∨ f = YM.Slice.heat a β := by
      simp only [w,nativeWord,List.mem_cons,List.mem_append,List.mem_replicate] at hf
      tauto
    rcases hc with h | h | h
    · simpa only [h] using hF'
    · simpa only [h] using hH
    · simpa only [h] using ht
  change Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
    w.get i ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2))
  exact (hmem _ hm).comp (((continuous_leafPublic_inv g a n).comp continuous_fst).prodMk
    ((continuous_leafPublic_inv g a n).comp continuous_snd))


#print axioms nativeWordContinuousPublic
end YangMills.PurityGap.Packet4.NativeWords
