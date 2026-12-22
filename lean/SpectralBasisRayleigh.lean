import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem basisRayleighUpper (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (eig : ι → ℝ) (he : ∀ i, T (b i) = eig i • b i)
    (s : Set ι) (c : ℝ) (hc : ∀ i ∉ s, eig i ≤ c)
    (x : H) (hx : ∀ i ∈ s, inner ℝ (b i) x = 0) :
    inner ℝ x (T x) ≤ c * ‖x‖^2 := by
  have ht := ((b.hasSum_repr x).mapL T).mapL (innerSL ℝ x)
  have ht' : HasSum (fun i => (inner ℝ x (b i) * inner ℝ (b i) x) * eig i)
      (inner ℝ x (T x)) := by
    change HasSum (fun i => innerSL ℝ x (T (b.repr x i • b i)))
      (innerSL ℝ x (T x)) at ht
    have hf : (fun i => innerSL ℝ x (T (b.repr x i • b i))) =
        (fun i => (inner ℝ x (b i) * inner ℝ (b i) x) * eig i) := by
      funext i
      rw [map_smul, he, innerSL_apply_apply, inner_smul_right, inner_smul_right, b.repr_apply_apply]
      ring
    rw [hf, innerSL_apply_apply] at ht
    exact ht
  have hnorm := (b.hasSum_inner_mul_inner x x).mul_right c
  rw [real_inner_self_eq_norm_sq, mul_comm] at hnorm
  refine hasSum_le (fun i => ?_) ht' hnorm
  by_cases hi : i ∈ s
  · rw [hx i hi, mul_zero, zero_mul, zero_mul]
  · have hn : 0 ≤ inner ℝ x (b i) * inner ℝ (b i) x := by
      rw [real_inner_comm x (b i)]
      exact mul_self_nonneg _
    exact mul_le_mul_of_nonneg_left (hc i hi) hn

/-- Finite-rank cutoff: if discarded basis directions all have eigenvalue
zero, every vector orthogonal to the retained ones is killed by T. -/
theorem basisFiniteRankTailZero (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (eig : ι → ℝ) (he : ∀ i, T (b i) = eig i • b i)
    (s : Finset ι) (hzero : ∀ i ∉ s, eig i = 0)
    (x : H) (hx : ∀ i ∈ s, inner ℝ (b i) x = 0) : T x = 0 := by
  classical
  have ht := (b.hasSum_repr x).mapL T
  have hf : (fun i => T (b.repr x i • b i)) = fun _ => (0 : H) := by
    funext i
    rw [map_smul, he, b.repr_apply_apply]
    by_cases hi : i ∈ s
    · simp [hx i hi]
    · simp [hzero i hi]
  rw [hf] at ht
  exact ht.unique hasSum_zero

end YangMills.PurityGap
#print axioms YangMills.PurityGap.basisRayleighUpper
#print axioms YangMills.PurityGap.basisFiniteRankTailZero
