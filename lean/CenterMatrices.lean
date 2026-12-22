import CenterRank
import YM.Next.FOUNDATIONS.SU2

/-! The representation and the central matrix are for the upstream SUtwo
group, definitionally the image of the concrete public gauge group. -/
noncomputable section
namespace YangMills.PurityGap.Center
open YM.Next.Foundations
set_option autoImplicit false

abbrev SUGroup := SUtwo.imageGroup

def defining : SUGroup →* Mat where
  toFun x := x.val.val
  map_mul' _ _ := rfl
  map_one' := rfl

def minus : SUGroup := by
  let w : Matrix.unitaryGroup (Fin 2) ℂ := ⟨-1, by constructor <;> simp⟩
  refine ⟨w,?_⟩
  change Matrix.det (-1 : Mat) = 1
  rw [Matrix.det_neg, Matrix.det_one]
  norm_num

theorem defining_minus : defining minus = -1 := rfl

theorem minus_central (a : SUGroup) : Commute minus a := by
  apply Subtype.ext
  apply Subtype.ext
  change (-1 : Mat) * defining a = defining a * (-1)
  simp

#print axioms defining_minus
#print axioms minus_central
end YangMills.PurityGap.Center
