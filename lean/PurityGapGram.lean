import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open MeasureTheory
open scoped BigOperators

namespace YangMills.PurityGap

variable {ι J C : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [MeasurableSpace C]

theorem finiteGramCycle (μ : Measure C) [SigmaFinite μ]
    (next : ι ≃ ι) (f : J → C → ℝ)
    (hi : ∀ j : ι → J, Integrable
      (fun x : ι → C => ∏ i, f (j i) (x i) * f (j i) (x (next i)))
        (Measure.pi fun _ : ι => μ)) :
    (∫ x : ι → C, (∏ i, ∑ j : J, f j (x i) * f j (x (next i)))
      ∂(Measure.pi fun _ : ι => μ)) =
    ∑ j : ι → J, ∏ i, ∫ z, f (j i) z * f (j (next.symm i)) z ∂μ := by
  classical
  simp only [Fintype.prod_sum]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∫ x : ι → C, (∏ i, f (j i) (x i) * f (j i) (x (next i)))
      ∂(Measure.pi fun _ : ι => μ)) =
        ∫ x : ι → C, (∏ i, f (j i) (x i) * f (j (next.symm i)) (x i))
          ∂(Measure.pi fun _ : ι => μ) := by
            apply integral_congr_ae
            filter_upwards with x
            simp only [Finset.prod_mul_distrib]
            have h := next.prod_comp (fun i => f (j (next.symm i)) (x i))
            simpa using congrArg (fun z : ℝ => (∏ i, f (j i) (x i))*z) h
    _ = _ := integral_fintype_prod_eq_prod (E := fun _ : ι => C)
      (μ := fun _ : ι => μ) (fun i z => f (j i) z * f (j (next.symm i)) z)

end YangMills.PurityGap

#print axioms YangMills.PurityGap.finiteGramCycle
