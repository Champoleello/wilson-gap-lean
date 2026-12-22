import SingleTour
import NativeStemCycle

noncomputable section
namespace YM.Extraction.Banks.RecoveredTour
open MeasureTheory Function Lattice Wilson Cells Table.Pairing Slice Slice.Time
open scoped BigOperators Matrix.Norms.Frobenius
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {G : Gauge} {a : Axis} (C : Family G) {N p : ℕ}

theorem contactTour (A : Table.PastTest C.book a) (B : Brick a G (C.side N p))
    (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (realizes : stem C A N p = B.value 0) (t : ℕ)
    (period : 2*B.width + t = (C.side N p).val) :
    (partition G (C.side N p) (C.beta N p) : ℂ) * Order.smears C N p (tied A.v A.v a) (withOther A A) =
      TimeKernel.closed (trans (C.side N p) G a)
        (TimeKernel.op (B.pulse (C.beta N p)) :: B.pulse (C.beta N p) :: List.replicate t (heat a (C.beta N p))) := by
  rw [at_cut C A A hq hs makes]
  unfold form
  rw [realizes]
  simp_rw [mul_comm (B.value 0 _)]
  simpa [plane] using
    (reflected_twoBrick_cycle (plane C N p a) rfl rfl B B 0 t (C.beta N p)
      (show B.width+0+B.width+t=(C.side N p).val from by omega))

#print axioms contactTour
end YM.Extraction.Banks.RecoveredTour
