import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem markedHilbertParseval (b : HilbertBasis ι ℂ E) (A B : E →L[ℂ] E)
    (hA : Summable (fun p : ι × ι => ‖⟪b p.1, A (b p.2)⟫_ℂ‖ ^ 2))
    (hB : Summable (fun p : ι × ι => ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2)) :
    Summable (fun i => ‖⟪b i, A (B (b i))⟫_ℂ‖) ∧
    (∑' i, ⟪b i, A (B (b i))⟫_ℂ) =
      ∑' p : ι × ι, ⟪b p.1, A (b p.2)⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ := by
  let f : ι × ι → ℂ := fun p => ⟪b p.1, A (b p.2)⟫_ℂ * ⟪b p.2, B (b p.1)⟫_ℂ
  have hf : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((hA.add hB).div_const 2)
    intro p
    dsimp [f]
    rw [norm_mul]
    nlinarith [sq_nonneg (‖⟪b p.1, A (b p.2)⟫_ℂ‖ - ‖⟪b p.2, B (b p.1)⟫_ℂ‖)]
  have he (i : ι) : (∑' j, f (i,j)) = ⟪b i, A (B (b i))⟫_ℂ := by
    simpa only [f, ContinuousLinearMap.adjoint_inner_left] using
      b.tsum_inner_mul_inner (A.adjoint (b i)) (B (b i))
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hf.prod, ?_⟩
  · intro i
    rw [← he i]
    exact norm_tsum_le_tsum_norm (hf.prod_factor i)
  · simp_rw [← he]
    exact (hf.of_norm.tsum_prod).symm

/-- Absolute diagonal convergence for a bounded insertion after a summable
clean spectral arc. The insertion need not be self-adjoint. -/
theorem markedCleanSpectralArc (b : HilbertBasis ι ℂ E) (A T : E →L[ℂ] E)
    (w : ι → ℂ) (hw : Summable (fun i => ‖w i‖))
    (hT : ∀ i, T (b i) = w i • b i) :
    Summable (fun i => ‖⟪b i, A (T (b i))⟫_ℂ‖) ∧
    (∑' i, ⟪b i, A (T (b i))⟫_ℂ) =
      ∑' i, w i * ⟪b i, A (b i)⟫_ℂ := by
  have he (i : ι) : ⟪b i, A (T (b i))⟫_ℂ = w i * ⟪b i, A (b i)⟫_ℂ := by
    rw [hT i, map_smul, inner_smul_right]
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hw.mul_left ‖A‖), ?_⟩
  · intro i
    have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hi : ‖⟪b i, A (b i)⟫_ℂ‖ ≤ ‖A‖ := by
      calc
        _ ≤ ‖b i‖ * ‖A (b i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = _ := by simp [hb]
    rw [he, norm_mul, mul_comm ‖A‖]
    exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
  · simp_rw [he]

#print axioms markedCleanSpectralArc
#print axioms markedHilbertParseval
end YangMills.PurityGap
