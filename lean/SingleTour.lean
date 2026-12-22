import YM.Slice.Calendar
import YM.Extraction.Pairs

noncomputable section
namespace YM.Extraction.Banks.RecoveredTour
open MeasureTheory Function Lattice Wilson Cells Table.Pairing Slice Slice.Time
open scoped BigOperators Matrix.Norms.Frobenius
set_option autoImplicit false
variable {G : Gauge} {a : Axis} (C : Family G) {N p : ℕ}

theorem smearIsMoment (A : Table.PastTest C.book a) :
    Order.smears C N p A.v A.f = moment (C.beta N p) (stem C A N p) := by
  classical
  unfold Order.smears moment stem
  rw [integral_finsetSum _ (fun x _ => continuous_integrable _ (elementary C A x)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [C.num, ← mul_assoc]
  simp only [base,weightValue,integral_const_mul]

theorem singleTour (A : Table.PastTest C.book a) (B : Brick a G (C.side N p))
    (realizes : stem C A N p = B.value 0) (t : ℕ)
    (period : B.width + t = (C.side N p).val) :
    (partition G (C.side N p) (C.beta N p) : ℂ) * Order.smears C N p A.v A.f =
      TimeKernel.closed (trans (C.side N p) G a)
        (B.pulse (C.beta N p) :: List.replicate t (heat a (C.beta N p))) := by
  let tour := B :: List.replicate t (Brick.step a G (C.side N p))
  have hd : duration tour = (C.side N p).val := by simpa [tour] using period
  have hw : word tour 0 = B.value 0 := by
    funext U
    simp [tour,read,crossing]
  have h := closed_eval tour (C.beta N p) 0 hd
  rw [hw] at h
  rw [smearIsMoment C A, realizes]
  simpa [cores,tour] using h

#print axioms smearIsMoment
#print axioms singleTour
end YM.Extraction.Banks.RecoveredTour
