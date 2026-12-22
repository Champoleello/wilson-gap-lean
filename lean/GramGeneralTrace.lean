import GramTraceCycle
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace YangMills.PurityGap

variable {J : Type*} [Fintype J] [DecidableEq J]

def matrixWalk (G : Matrix J J ℝ) (a b : J) {n : ℕ} (w : Fin n → J) : ℝ :=
  let v : Fin (n+2) → J := Fin.cons a (Fin.snoc w b)
  ∏ t : Fin (n+1), G (v t.castSucc) (v t.succ)

theorem matrixWalk_cons (G : Matrix J J ℝ) (a b c : J) {n : ℕ} (w : Fin n → J) :
    matrixWalk G a b (Fin.cons c w) = G a c * matrixWalk G c b w := by
  unfold matrixWalk
  dsimp only
  rw [← Fin.cons_snoc_eq_snoc_cons c w b, Fin.prod_univ_succ]
  simp [Fin.cons_succ]

theorem matrixPowWalk (G : Matrix J J ℝ) (n : ℕ) (a b : J) :
    (G ^ (n+1)) a b = ∑ w : Fin n → J, matrixWalk G a b w := by
  induction n generalizing a with
  | zero =>
    simp [matrixWalk]; rw [show (0 : Fin 1) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => J)) _ _
    rintro ⟨c,w⟩
    exact (matrixWalk_cons G a b c w).symm

theorem matrixTracePowForward (G : Matrix J J ℝ) (n : ℕ) :
    Matrix.trace (G ^ (n+1)) =
      ∑ j : Fin (n+1) → J, ∏ t, G (j t) (j (finRotate (n+1) t)) := by
  classical
  rw [Matrix.trace]
  change (∑ a : J, (G ^ (n+1)) a a) = _
  simp_rw [matrixPowWalk]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => J)) _ _
  rintro ⟨a,w⟩
  change matrixWalk G a a w = ∏ t, G (Fin.cons (α := fun _ => J) a w t) (Fin.cons (α := fun _ => J) a w (finRotate (n+1) t))
  unfold matrixWalk
  dsimp only
  rw [Fin.cons_snoc_eq_snoc_cons]
  apply Finset.prod_congr rfl
  intro t _
  rw [Fin.snoc_castSucc]
  congr 1
  refine Fin.lastCases ?_ (fun u => ?_) t
  · rw [show (Fin.last n).succ = Fin.last (n+1) by rfl,Fin.snoc_last,finRotate_last,Fin.cons_zero]
  · have hh : finRotate (n+1) u.castSucc = u.succ := by
      exact finRotate_of_lt u.isLt
    rw [hh, Fin.succ_castSucc, Fin.snoc_castSucc]

theorem matrixTracePowBackward (G : Matrix J J ℝ) (hG : ∀ i j, G i j = G j i) (n : ℕ) :
    Matrix.trace (G ^ (n+1)) =
      ∑ j : Fin (n+1) → J, ∏ t, G (j t) (j ((finRotate (n+1)).symm t)) := by
  rw [matrixTracePowForward]
  apply Finset.sum_congr rfl
  intro j _
  have h := Equiv.prod_comp (finRotate (n+1))
    (fun t => G (j t) (j ((finRotate (n+1)).symm t)))
  simp only [Equiv.symm_apply_apply] at h
  simp_rw [hG] at h
  exact h

open MeasureTheory

theorem periodicGramTrace {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (φ : J → X → ℝ) (hi : ∀ i j, Integrable (fun z => φ i z * φ j z) μ)
    (P : ℕ) (hP : 2 ≤ P) :
    (∫ x : Fin P → X, (∏ t, ∑ i : J, φ i (x t) * φ i (x (finRotate P t)))
      ∂(Measure.pi fun _ : Fin P => μ)) = Matrix.trace (featureGram μ φ ^ P) := by
  rw [periodicGramCycle μ φ hi P hP]
  cases P with
  | zero => omega
  | succ n =>
    symm
    apply matrixTracePowBackward
    intro i j
    simp [featureGram, mul_comm]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.matrixPowWalk

#print axioms YangMills.PurityGap.matrixTracePowBackward

#print axioms YangMills.PurityGap.periodicGramTrace
