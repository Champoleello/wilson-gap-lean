import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
variable (μ : Measure X) [SigmaFinite μ] (d : ι)

def restoreMarkedSlice (x : {t : ι // t ≠ d} → X) (y : X) (t : ι) : X :=
  if ht : t ≠ d then x ⟨t,ht⟩ else y

theorem markedSliceFubini (F : (ι → X) → ℂ)
    (hF : Integrable (fun p : ({t : ι // t ≠ d} → X) × X => F (restoreMarkedSlice d p.1 p.2))
      ((Measure.pi fun _ => μ).prod μ)) :
    (∫ x : ι → X, F x ∂Measure.pi (fun _ => μ)) =
      ∫ x : {t : ι // t ≠ d} → X, (∫ y, F (restoreMarkedSlice d x y) ∂μ) ∂Measure.pi (fun _ => μ) := by
  let p : ι → Prop := fun t => t ≠ d
  letI : Unique {t : ι // ¬p t} :=
    ⟨⟨⟨d, by simp [p]⟩⟩, fun x => Subtype.ext (by simpa [p] using x.property)⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) p
  let e' := (MeasurableEquiv.refl ({t : ι // p t} → X)).prodCongr
    (MeasurableEquiv.piUnique (fun _ : {t : ι // ¬p t} => X))
  have h₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : {t : ι // p t} => μ)).prod
    (measurePreserving_piUnique (fun _ : {t : ι // ¬p t} => μ))
  have hm : MeasurePreserving (e.trans e') (Measure.pi fun _ : ι => μ)
      ((Measure.pi fun _ : {t : ι // p t} => μ).prod μ) := h₂.comp h₁
  rw [← integral_prod _ hF]
  rw [← hm.integral_comp' (fun q => F (restoreMarkedSlice d q.1 q.2))]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  funext t
  by_cases ht : t ≠ d
  · simp [restoreMarkedSlice, ht, e, e', p] <;> rfl
  · have he : t = d := not_ne_iff.mp ht
    subst t
    simp [restoreMarkedSlice, e, e', p] <;> rfl

#print axioms markedSliceFubini
end YangMills.PurityGap
