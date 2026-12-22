import MarkedSliceFubini

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Index set after deleting the two endpoint slices. -/
abbrev markedInterior (p : ι) (q : {t : ι // t ≠ p}) :=
  {t : {s : ι // s ≠ p} // t ≠ q}

def restoreMarkedEndpoints (p : ι) (q : {t : ι // t ≠ p})
    (x : markedInterior p q → X) (a b : X) : ι → X :=
  restoreMarkedSlice p (restoreMarkedSlice q x b) a

def markedRestKernel (p : ι) (q : {t : ι // t ≠ p}) (R : (ι → X) → ℂ) (a b : X) :=
  ∫ x : markedInterior p q → X, R (restoreMarkedEndpoints p q x a b) ∂Measure.pi (fun _ => μ)

/-- Ordered endpoints are retained; the clean kernel is contracted in the opposite order. -/
theorem markedRestKernelFubini (p : ι) (q : {t : ι // t ≠ p})
    (R : (ι → X) → ℂ) (C : X × X → ℂ)
    (h₁ : Integrable (fun w : ({t : ι // t ≠ p} → X) × X =>
      R (restoreMarkedSlice p w.1 w.2) * C (w.1 q,w.2)) ((Measure.pi fun _ => μ).prod μ))
    (h₂ : Integrable (fun w : (markedInterior p q → X) × X =>
      ∫ a, R (restoreMarkedEndpoints p q w.1 a w.2) * C (w.2,a) ∂μ)
      ((Measure.pi fun _ => μ).prod μ))
    (h₃ : Integrable (fun w : (markedInterior p q → X) × (X × X) =>
      R (restoreMarkedEndpoints p q w.1 w.2.1 w.2.2) * C (w.2.2,w.2.1))
      ((Measure.pi fun _ => μ).prod (μ.prod μ)))
    (h₄ : ∀ x : markedInterior p q → X, Integrable (fun w : X × X =>
      R (restoreMarkedEndpoints p q x w.1 w.2) * C (w.2,w.1)) (μ.prod μ)) :
    (∫ x : ι → X, R x * C (x q.val,x p) ∂Measure.pi (fun _ => μ)) =
      ∫ z : X × X, markedRestKernel μ p q R z.1 z.2 * C (z.2,z.1) ∂μ.prod μ := by
  let F := fun x : ι → X => R x * C (x q.val,x p)
  have hp (x : {t : ι // t ≠ p} → X) (a : X) :
      F (restoreMarkedSlice p x a) = R (restoreMarkedSlice p x a) * C (x q,a) := by
    simp [F, restoreMarkedSlice, q.property]
  have h₁' : Integrable (fun w : ({t : ι // t ≠ p} → X) × X =>
    F (restoreMarkedSlice p w.1 w.2)) ((Measure.pi fun _ => μ).prod μ) := by
    simp_rw [hp]
    exact h₁
  change (∫ x, F x ∂_) = _
  rw [markedSliceFubini μ p F h₁']
  simp_rw [hp]
  let G := fun y : {t : ι // t ≠ p} → X => ∫ a,
    R (restoreMarkedSlice p y a) * C (y q,a) ∂μ
  have hG (x : markedInterior p q → X) (b : X) :
      G (restoreMarkedSlice q x b) =
        ∫ a, R (restoreMarkedEndpoints p q x a b) * C (b,a) ∂μ := by
    simp [G,restoreMarkedEndpoints,restoreMarkedSlice]
  have h₂' : Integrable (fun w : (markedInterior p q → X) × X =>
      G (restoreMarkedSlice q w.1 w.2)) ((Measure.pi fun _ => μ).prod μ) := by
    simp_rw [hG]
    exact h₂
  change (∫ y, G y ∂_) = _
  rw [markedSliceFubini μ q G h₂']
  simp_rw [hG]
  calc
    _ = ∫ x : markedInterior p q → X, (∫ w : X × X,
      R (restoreMarkedEndpoints p q x w.1 w.2) * C (w.2,w.1) ∂μ.prod μ)
      ∂Measure.pi (fun _ => μ) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [integral_prod_symm _ (h₄ x)]
    _ = _ := by
      rw [integral_integral_swap h₃]
      apply integral_congr_ae
      filter_upwards with z
      rw [integral_mul_const]
      rfl

#print axioms markedRestKernelFubini
end YangMills.PurityGap
