import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology BigOperators
namespace YangMills.PurityGap

theorem finiteCycleLimit {ι C : Type*} [Fintype ι] [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ] (next : ι ≃ ι)
    (K : ℕ → C → C → ℝ) (k : C → C → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ n : ℕ, AEStronglyMeasurable
      (fun x : ι → C => ∏ i, K n (x i) (x (next i))) (Measure.pi fun _ : ι => μ))
    (hb : ∀ n x y, ‖K n x y‖ ≤ B)
    (hc : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (k x y))) :
    Tendsto (fun n => ∫ x : ι → C, (∏ i, K n (x i) (x (next i)))
        ∂(Measure.pi fun _ : ι => μ)) atTop
      (𝓝 (∫ x : ι → C, (∏ i, k (x i) (x (next i))) ∂(Measure.pi fun _ : ι => μ))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ Fintype.card ι)
  · exact Eventually.of_forall hm
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
      rw [norm_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => hb n (x i) (x (next i)))
  · exact integrable_const _
  · exact ae_of_all _ fun x => tendsto_finsetProd _ fun i _ => hc (x i) (x (next i))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.finiteCycleLimit
