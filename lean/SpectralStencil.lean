import OperatorHS
open scoped BigOperators InnerProductSpace
noncomputable section
namespace YMThermalHS.SparseStencil
open Function
set_option autoImplicit false
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def weights (q : ℝ) : Fin 3 → ℝ := ![q,-(1+q),1]

theorem real_polynomial (q r : ℝ) (s n : ℕ) :
    (∑ j : Fin 3, weights q j * r^((n+j.val)*s)) =
      (r^s)^n * ((1-r^s)*(q-r^s)) := by
  have he (j : Fin 3) : r^((n+j.val)*s) = (r^s)^n * (r^s)^j.val := by
    rw [Nat.mul_comm, pow_mul, pow_add]
  simp [he,weights,Fin.sum_univ_three]
  ring

private theorem basis_positive (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E) (d : I → ℝ)
    (eig : ∀ i, A (b i) = (d i : ℂ) • b i) (hd : ∀ i, 0 ≤ d i) (ξ : E) :
    0 ≤ (⟪ξ,A ξ⟫_ℂ).re := by
  let L : E →L[ℂ] ℂ := (innerSL ℂ ξ).comp A
  have hh := (b.hasSum_repr ξ).mapL (Complex.reCLM.comp (L.restrictScalars ℝ))
  have he (i : I) : (Complex.reCLM.comp (L.restrictScalars ℝ)) (b.repr ξ i • b i) =
      d i * Complex.normSq (b.repr ξ i) := by
    change (⟪ξ,A (b.repr ξ i • b i)⟫_ℂ).re = _
    rw [map_smul,eig,smul_smul,inner_smul_right]
    rw [show ⟪ξ,b i⟫_ℂ = star (b.repr ξ i) by rw [b.repr_apply_apply]; exact (inner_conj_symm _ _).symm]
    rw [show (b.repr ξ i * (d i : ℂ)) * star (b.repr ξ i) =
      (d i : ℂ) * (b.repr ξ i * (starRingEnd ℂ) (b.repr ξ i)) by
        rw [Complex.star_def]; ring, Complex.mul_conj]
    simp
  change 0 ≤ (Complex.reCLM.comp (L.restrictScalars ℝ)) ξ
  rw [← hh.tsum_eq]
  exact tsum_nonneg fun i => by rw [he]; exact mul_nonneg (hd i) (Complex.normSq_nonneg _)

theorem reInner_filter_nonneg (b : HilbertBasis I ℂ E) (o : I) (R : E →L[ℂ] E) (r : I → ℝ)
    (eig : ∀ i, R (b i) = (r i : ℂ) • b i) (hr : ∀ i, 0 ≤ r i) (ho : r o = 1)
    (q : ℝ) (hq : q ≤ 1) (s n : ℕ) (hband : ∀ i, i ≠ o → r i ^ s ≤ q) (ξ : E) :
    0 ≤ (⟪ξ,(∑ j : Fin 3, (weights q j : ℂ) • R^((n+j.val)*s)) ξ⟫_ℂ).re := by
  let d i := (r i^s)^n * ((1-r i^s)*(q-r i^s))
  apply basis_positive b _ d _ _ ξ
  · intro i
    dsimp only [d]
    rw [← real_polynomial]
    simp only [sum_apply, smul_apply, pow_on_basis R b r eig,
      smul_smul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
  · intro i
    by_cases h : i=o
    · simp [d,h,ho]
    · have hq' := hband i h
      exact mul_nonneg (pow_nonneg (pow_nonneg (hr i) _) _)
        (mul_nonneg (sub_nonneg.mpr (hq'.trans hq)) (sub_nonneg.mpr hq'))

theorem reInner_marked_nonneg (b : HilbertBasis I ℂ E) (o : I) (R X : E →L[ℂ] E) (r : I → ℝ)
    (eig : ∀ i, R (b i) = (r i : ℂ) • b i) (hr : ∀ i, 0 ≤ r i) (ho : r o = 1)
    (q : ℝ) (hq : q ≤ 1) (s n cap : ℕ) (hband : ∀ i, i ≠ o → r i ^ s ≤ q) :
    0 ≤ (⟪b o,(∑ j : Fin 3, (weights q j : ℂ) •
      (X.adjoint * R^((n+j.val)*s) * X * R^(cap-(n+j.val)*s))) (b o)⟫_ℂ).re := by
  have hh := reInner_filter_nonneg b o R r eig hr ho q hq s n hband (X (b o))
  simp only [sum_apply, smul_apply, inner_sum,
    inner_smul_right] at hh ⊢
  simp only [mul_apply_eq_comp, pow_on_basis R b r eig, ho, one_pow, Complex.ofReal_one,
    one_smul, ContinuousLinearMap.adjoint_inner_right]
  exact hh

#print axioms reInner_filter_nonneg
#print axioms reInner_marked_nonneg
end YMThermalHS.SparseStencil
