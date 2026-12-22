import MarkedCycleCleanCut
import MarkedSliceFubini
import MarkedKernelComposition

noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedCleanArcIntegration {M : ℕ} [NeZero M]
    (K : ZMod M → X → X → ℂ) (J : X × X → ℂ)
    (c : ZMod M) (hc0 : c+1 ≠ c)
    (hc : K c = fun x y => J (x,y)) (hc1 : K (c+1) = fun x y => J (x,y))
    (y₀ : X)
    (hi : Integrable
      (fun p : ({t : ZMod M // t ≠ c+1} → X) × X =>
        ∏ t, K t (restoreMarkedSlice (c+1) p.1 p.2 t)
          (restoreMarkedSlice (c+1) p.1 p.2 (t+1)))
      ((Measure.pi fun _ => μ).prod μ)) :
    (∫ x : ZMod M → X, (∏ t, K t (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
      ∫ x : {t : ZMod M // t ≠ c+1} → X,
        let u := restoreMarkedSlice (c+1) x y₀
        (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (u t) (u (t+1))) *
        markedConvolution μ J J (u c, u (c+1+1)) ∂Measure.pi (fun _ => μ) := by
  classical
  rw [markedSliceFubini μ (c+1) _ hi]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only
  let u := restoreMarkedSlice (c+1) x y₀
  have hca : c ≠ c+1 := hc0.symm
  have hcb : c+1+1 ≠ c+1 := fun he => hc0 (add_right_cancel he)
  have hp (y : X) :
      (∏ t, K t (restoreMarkedSlice (c+1) x y t) (restoreMarkedSlice (c+1) x y (t+1))) =
      (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (u t) (u (t+1))) *
      (J (u c,y) * J (y,u (c+1+1))) := by
    let v := restoreMarkedSlice (c+1) x y
    have hv (t) (ht : t ≠ c+1) : v t = u t := by simp [v,u,restoreMarkedSlice,ht]
    have hv' : v (c+1) = y := by simp [v,restoreMarkedSlice]
    rw [markedCycleTwoCleanCut K (fun a b => J (a,b)) c hc0 hc hc1 v,
      markedCycleRestIgnoresInterior K c v u hv, hv c hca, hv (c+1+1) hcb, hv']
  simp_rw [hp, integral_const_mul]
  rfl

#print axioms markedCleanArcIntegration
end YangMills.PurityGap
