import PurityGapGram
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace YangMills.PurityGap

variable {J X : Type*} [Fintype J] [MeasurableSpace X]

def featureGram (μ : Measure X) (φ : J → X → ℝ) : Matrix J J ℝ :=
  fun i j => ∫ z, φ i z * φ j z ∂μ

theorem periodicGramCycle (μ : Measure X) [SigmaFinite μ] (φ : J → X → ℝ)
    (hi : ∀ i j, Integrable (fun z => φ i z * φ j z) μ)
    (P : ℕ) (_hP : 2 ≤ P) :
    (∫ x : Fin P → X, (∏ t, ∑ i : J, φ i (x t) * φ i (x (finRotate P t)))
      ∂(Measure.pi fun _ : Fin P => μ)) =
    ∑ j : Fin P → J, ∏ t, featureGram μ φ (j t) (j ((finRotate P).symm t)) := by
  apply finiteGramCycle μ (finRotate P) φ
  intro j
  have hh : (fun x : Fin P → X => ∏ t, φ (j t) (x t) * φ (j t) (x (finRotate P t))) =
      fun x => ∏ t, φ (j t) (x t) * φ (j ((finRotate P).symm t)) (x t) := by
    funext x
    simp only [Finset.prod_mul_distrib]
    have h := Equiv.prod_comp (finRotate P) (fun t => φ (j ((finRotate P).symm t)) (x t))
    simp only [Equiv.symm_apply_apply] at h
    exact congrArg (fun z : ℝ => (∏ i, φ (j i) (x i))*z) h
  rw [hh]
  exact Integrable.fintype_prod_dep (fun t => hi (j t) (j ((finRotate P).symm t)))

theorem matrixTraceSquareCycle [DecidableEq J] (G : Matrix J J ℝ) :
    Matrix.trace (G ^ 2) =
      ∑ j : Fin 2 → J, ∏ t, G (j t) (j ((finRotate 2).symm t)) := by
  classical
  rw [pow_two, Matrix.trace]
  change (∑ i : J, ∑ j : J, G i j * G j i) = _
  rw [← Fintype.sum_prod_type']
  apply (Fintype.sum_equiv (finTwoArrowEquiv J).symm _ _ ?_)
  intro p
  have h0 : (finRotate 2).symm 0 = 1 := by decide
  have h1 : (finRotate 2).symm 1 = 0 := by decide
  rw [Fin.prod_univ_two, h0, h1]
  rfl

theorem periodicGramTraceTwo [DecidableEq J] (μ : Measure X) [SigmaFinite μ]
    (φ : J → X → ℝ) (hi : ∀ i j, Integrable (fun z => φ i z * φ j z) μ) :
    (∫ x : Fin 2 → X, (∏ t, ∑ i : J, φ i (x t) * φ i (x (finRotate 2 t)))
      ∂(Measure.pi fun _ : Fin 2 => μ)) = Matrix.trace (featureGram μ φ ^ 2) := by
  rw [periodicGramCycle μ φ hi 2 (by decide), matrixTraceSquareCycle]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.periodicGramCycle

#print axioms YangMills.PurityGap.matrixTraceSquareCycle

#print axioms YangMills.PurityGap.periodicGramTraceTwo
