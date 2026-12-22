import NativeStemCycle
import CanonicalCutTrace
/- Candidate source, waiting for serial build slot. D = list length, not period in lattice steps. -/
noncomputable section
namespace YangMills.PurityGap.Packet4
open MeasureTheory
open scoped BigOperators
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
variable (E : X ≃ᵐ Y) (k : List (YM.TimeKernel.K X)) [NeZero k.length]

def compressedFamily (u : ZMod k.length) (x y : Y) : ℂ :=
  k.get ((ZMod.finEquiv k.length).symm u) (E.symm x) (E.symm y)

theorem closedAsCompressedCycle (he : MeasurePreserving E μ ν) :
    YM.TimeKernel.closed μ k =
      ∫ x : ZMod k.length → Y,
        ∏ u, compressedFamily E k u (x u) (x (u+1))
        ∂Measure.pi (fun _ => ν) := by
  let f := ZMod.finEquiv k.length
  let P := MeasurableEquiv.arrowCongr' f.toEquiv E
  let V := fun x : ZMod k.length → Y =>
    ∏ u, compressedFamily E k u (x u) (x (u+1))
  have hP : MeasurePreserving P (Measure.pi (fun _ : Fin k.length => μ))
        (Measure.pi (fun _ : ZMod k.length => ν)) :=
    measurePreserving_arrowCongr' (fun _ => μ) (fun _ => ν) f.toEquiv E (fun _ => he)
  change YM.TimeKernel.closed μ k = ∫ x, V x ∂_
  rw [← hP.integral_comp' V]
  unfold YM.TimeKernel.closed
  apply integral_congr_ae
  filter_upwards with x
  change (∏ i : Fin k.length, k.get i (x i) (x (finRotate k.length i))) =
      ∏ u : ZMod k.length, compressedFamily E k u (P x u) (P x (u+1))
  rw [← f.toEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  have hs : f (finRotate k.length i) = f i+1 := by rw [finRotate_apply, map_add, map_one]
  change k.get i (x i) (x (finRotate k.length i)) =
    compressedFamily E k (f i) (P x (f i)) (P x (f i + 1))
  rw [← hs]
  have hcoord (i : Fin k.length) : P x (f i) = E (x i) := by
    change E (x (f.symm (f i))) = E (x i)
    simp
  rw [hcoord,hcoord]
  simp [compressedFamily,f]

end YangMills.PurityGap.Packet4
