import NativeStemCycle
import CanonicalCutTrace
import Mathlib.Order.Fin.Tuple

/- Candidate source, not elaborated. No import edits to either original packet. -/
noncomputable section
namespace YangMills.PurityGap.Packet4
open MeasureTheory
open YM.Lattice

def transverse (a : YM.Axis) : Fin 3 ≃o YM.Slice.Flat a :=
  finSuccAboveOrderIso a

def rowIndex (a : YM.Axis) (n : Side) : YM.Slice.Row a n ≃ Spatial n.val :=
  (transverse a).symm.toEquiv.arrowCongr (Equiv.refl (Per n))

def tileIndex (a : YM.Axis) (n : Side) : YM.Slice.Tile a n ≃ (Spatial n.val × Fin 3) :=
  (rowIndex a n).prodCongr (transverse a).symm.toEquiv

def leafPublic (g : GaugeGroup) (a : YM.Axis) (n : Side) :
    YM.Slice.Leaf g.core a n ≃ᵐ WilsonSlice g n.val :=
  MeasurableEquiv.piCongrLeft (fun _ : Spatial n.val × Fin 3 => g.image) (tileIndex a n)

theorem leafPublic_haar (g : GaugeGroup) (a : YM.Axis) (n : Side) :
    MeasurePreserving (leafPublic g a n) (YM.Slice.trans n g.core a)
      (wilsonSpatialHaar (L := n.val) g.core.probHaar) :=
  measurePreserving_piCongrLeft (fun _ : Spatial n.val × Fin 3 => g.core.probHaar) (tileIndex a n)

def threadPublic (g : GaugeGroup) (a : YM.Axis) (n : Side) :
    YM.Slice.Thread g.core a n ≃ᵐ (Spatial n.val → g.image) :=
  MeasurableEquiv.piCongrLeft (fun _ : Spatial n.val => g.image) (rowIndex a n)

theorem threadPublic_haar (g : GaugeGroup) (a : YM.Axis) (n : Side) :
    MeasurePreserving (threadPublic g a n) (YM.Slice.threads n g.core a)
      (Measure.pi fun _ : Spatial n.val => g.core.probHaar) :=
  measurePreserving_piCongrLeft (fun _ : Spatial n.val => g.core.probHaar) (rowIndex a n)

theorem samePartition (g : GaugeGroup) (n : Side) (β : ℝ) :
    rectangularWilsonPartition g n.val n.val β g.core.probHaar =
      YM.Wilson.partition g.core n β := by
  letI : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
    inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
  rw [public_partition_exact g n β g.core.probHaar]
  simp_rw [energy_eq]
  rfl

end YangMills.PurityGap.Packet4
