import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Pi

namespace YangMills.PurityGap

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A subspace of dimension greater than k meets the common kernel of k
linear forms nontrivially. In the spectral application the forms are inner
products with the first k orthonormal eigenvectors. -/
theorem exists_nonzero_in_orthogonal_cut (W : Submodule 𝕜 E) (k : ℕ)
    (L : Fin k → E →ₗ[𝕜] 𝕜) (hd : k < Module.finrank 𝕜 W) :
    ∃ x : W, x ≠ 0 ∧ ∀ i, L i x = 0 := by
  let f : W →ₗ[𝕜] (Fin k → 𝕜) :=
    LinearMap.pi fun i => (L i).comp W.subtype
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    have hk : Module.finrank 𝕜 W ≤ k := by simpa using hh
    exact (not_le_of_gt hd) hk
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨x - y, sub_ne_zero.mpr hne, fun i => ?_⟩
  have hz : f (x-y) = 0 := by rw [map_sub, heq, sub_self]
  exact congrFun hz i

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Upper min–max direction: the quadratic form on some vector in every
(k+1)-plane is at most the tail spectral bound. The only analytic input is
the bound on the actual orthogonal complement. -/
theorem minmaxUpperOfOrthogonalTail (W : Submodule ℝ E) (k : ℕ)
    (L : Fin k → E →ₗ[ℝ] ℝ) (hd : k < Module.finrank ℝ W)
    (q normSq : E → ℝ) (c : ℝ)
    (ht : ∀ x : E, (∀ i, L i x = 0) → q x ≤ c * normSq x) :
    ∃ x : W, x ≠ 0 ∧ q x ≤ c * normSq x := by
  obtain ⟨x, hx, hL⟩ := exists_nonzero_in_orthogonal_cut W k L hd
  exact ⟨x, hx, ht x hL⟩

open scoped InnerProductSpace

theorem minmaxUpperComplex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (W : Submodule ℂ H) (k : ℕ) (u : Fin k → H)
    (hd : k < Module.finrank ℂ W) (c : ℝ)
    (tail : ∀ x : H, (∀ i, inner ℂ (u i) x = 0) →
      (inner ℂ x (T x)).re ≤ c * ‖x‖^2) :
    ∃ x : W, x ≠ 0 ∧ (inner ℂ (x : H) (T x)).re ≤ c * ‖(x : H)‖^2 := by
  obtain ⟨x, hx, hxorth⟩ := exists_nonzero_in_orthogonal_cut W k
    (fun i => innerₛₗ ℂ (u i)) hd
  exact ⟨x, hx, tail x hxorth⟩

/-- The order/norm comparison needed for kth eigenvalues, with the
two spectral subspaces represented by their quadratic form bounds. -/
theorem compareEigenvalueCuts {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A T : H →L[ℂ] H) (W : Submodule ℂ H) (k : ℕ) (u : Fin k → H)
    (hd : k < Module.finrank ℂ W) (a c δ : ℝ)
    (head : ∀ x : W, a * ‖(x : H)‖^2 ≤ (inner ℂ (x : H) (A x)).re)
    (tail : ∀ x : H, (∀ i, inner ℂ (u i) x = 0) →
      (inner ℂ x (T x)).re ≤ c * ‖x‖^2)
    (perturb : ∀ x : H, (inner ℂ x (A x)).re ≤
      (inner ℂ x (T x)).re + δ * ‖x‖^2) :
    a ≤ c + δ := by
  obtain ⟨x, hx, ht⟩ := minmaxUpperComplex T W k u hd c tail
  have hxH : (x : H) ≠ 0 := by
    intro hz
    exact hx (Subtype.ext hz)
  have hn : 0 < ‖(x : H)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hxH)
  apply le_of_mul_le_mul_right ?_ hn
  rw [add_mul]
  exact (head x).trans ((perturb x).trans (add_le_add_left ht _))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.exists_nonzero_in_orthogonal_cut
#print axioms YangMills.PurityGap.minmaxUpperOfOrthogonalTail

#print axioms YangMills.PurityGap.minmaxUpperComplex

#print axioms YangMills.PurityGap.compareEigenvalueCuts
