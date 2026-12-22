import WilsonPolynomialSlab
import MarkedCycleCleanCut

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem wilsonRibbonMonomialClean {σ : Type*} {g : GaugeGroup} {L M : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (m : σ →₀ ℕ) (c : ZMod M) (h : ∀ j ∈ m.support, loc j ≠ c) :
    complexMarkedKernel β haar (ribbonMonomial loc read m c) =
      (fun x y => (publicWilsonKernel β haar x y : ℂ)) := by
  classical
  have he : m.support.filter (fun j => loc j = c) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  funext x y
  simp only [complexMarkedKernel, ribbonMonomial, he, Finset.prod_empty, mul_one,
    publicWilsonKernel, integral_complex_ofReal]

theorem wilsonRibbonMonomialTwoCleanCut {σ : Type*} {g : GaugeGroup} {L M : ℕ}
    [NeZero L] [NeZero M] (β : ℝ) (haar : Measure g.image) (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (m : σ →₀ ℕ) (c : ZMod M) (hneq : c+1 ≠ c)
    (hc : ∀ j ∈ m.support, loc j ≠ c)
    (hc1 : ∀ j ∈ m.support, loc j ≠ c+1)
    (x : ZMod M → SpatialConfiguration g L) :
    let K := fun t => complexMarkedKernel β haar (ribbonMonomial loc read m t)
    let J := fun a b => (publicWilsonKernel β haar a b : ℂ)
    (∏ t, K t (x t) (x (t+1))) =
      (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (x t) (x (t+1))) *
        (J (x c) (x (c+1)) * J (x (c+1)) (x (c+1+1))) := by
  exact markedCycleTwoCleanCut (fun t => complexMarkedKernel β haar (ribbonMonomial loc read m t))
    (fun (a b : SpatialConfiguration g L) => (publicWilsonKernel β haar a b : ℂ)) c hneq
    (wilsonRibbonMonomialClean β haar loc read m c hc)
    (wilsonRibbonMonomialClean β haar loc read m (c+1) hc1) x

#print axioms wilsonRibbonMonomialTwoCleanCut
end YangMills.PurityGap

namespace YangMills.PurityGap

/-- Rewriting the marked cycle at a common cut does not renormalize it.
The support test is required only on the monomials with nonzero coefficient. -/
theorem normalizedPolynomialWilsonCleanCut {σ : Type*} {g : GaugeGroup} {L M : ℕ}
    [NeZero L] [NeZero M] (β : ℝ) (haar : Measure g.image)
    (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (P : MvPolynomial σ ℂ) (c : ZMod M) (hneq : c+1 ≠ c)
    (hc : ∀ m ∈ P.support, ∀ j ∈ m.support, loc j ≠ c)
    (hc1 : ∀ m ∈ P.support, ∀ j ∈ m.support, loc j ≠ c+1) :
    let μ := Measure.pi fun _ : Spatial L × Fin 3 => haar
    let Z := rectangularWilsonPartition g L M β haar
    let K := fun m t => complexMarkedKernel β haar (ribbonMonomial loc read m t)
    let J := fun a b => (publicWilsonKernel β haar a b : ℂ)
    Z⁻¹ • (∑ m ∈ P.support, P.coeff m *
      ∫ x : ZMod M → SpatialConfiguration g L, (∏ t, K m t (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
    Z⁻¹ • (∑ m ∈ P.support, P.coeff m *
      ∫ x : ZMod M → SpatialConfiguration g L,
        (∏ t ∈ (Finset.univ.erase c).erase (c+1), K m t (x t) (x (t+1))) *
          (J (x c) (x (c+1)) * J (x (c+1)) (x (c+1+1))) ∂Measure.pi (fun _ => μ)) := by
  classical
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact wilsonRibbonMonomialTwoCleanCut β haar loc read m c hneq (hc m hm) (hc1 m hm) x

#print axioms normalizedPolynomialWilsonCleanCut
end YangMills.PurityGap
