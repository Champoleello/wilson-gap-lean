import TranslatedPair
import HeatGram

noncomputable section
namespace YM.Extraction.MovingTest
open Set Filter Function Lattice MeasureTheory Table.Pairing Word
open YMAudit
open scoped Topology ContDiff NNReal InnerProductSpace ComplexConjugate BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
variable {G : Gauge} {R : Register G}

private theorem carried {n : ℕ} (a : Axis) (s : ℝ) (v : Fin n → R.Token) (x : Points n) :
    realize v (shift a s x) = carry (realize v x) (s • basis a) := by
  simp [carry,realize,List.map_ofFn,Function.comp_def]

/-- Move a real Euclidean integration variable, not a torus observable. -/
theorem translatedIntegral (T : Table R) (hS : T.Symmetric) (hT : T.Smooth)
    (Q W : Table.PastTest R timeAxis) (s : ℝ≥0) :
    (withOther Q (translated W s s.property)).applyTo (fun x => T.read x (tied Q.v W.v timeAxis)) =
      ∫ z, shiftKernel T s Q W z ∂volume.prod volume := by
  let e : (Points Q.n × Points W.n) ≃ₜ (Points Q.n × Points W.n) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.addRight ((s:ℝ) • direction timeAxis W.n))
  have he : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume _)
  have hh := at_integral T hS hT Q (translated W s s.property)
  change (withOther Q (translated W s s.property)).applyTo (fun x => T.read x (tied Q.v W.v timeAxis)) = _ at hh
  calc
    _ = ∫ z, T.smeared timeAxis Q (translated W s s.property) z ∂volume.prod volume := hh
    _ = ∫ z, T.smeared timeAxis Q (translated W s s.property) (e z) ∂volume.prod volume :=
      (he.integral_comp e.measurableEmbedding _).symm
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ ?_)
      rintro ⟨x,y⟩
      change star (Q.f x) * ((translated W s s.property).f (shift timeAxis (s:ℝ) y)) *
        T.gram timeAxis (realize Q.v x) (realize W.v (shift timeAxis (s:ℝ) y)) = _
      rw [translated_apply,show shift timeAxis (-(s:ℝ)) (shift timeAxis (s:ℝ) y) = y by
        simpa only [neg_neg] using shift_inv timeAxis (-(s:ℝ)) y, carried]
      rfl

end YM.Extraction.MovingTest
#print axioms YM.Extraction.MovingTest.translatedIntegral
