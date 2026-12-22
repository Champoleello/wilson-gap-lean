import MarkedHilbertParseval

noncomputable section
open scoped ENNReal InnerProductSpace
namespace YangMills.PurityGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem markedHilbertTraceBound (b : HilbertBasis ι ℂ E) (A B : E →L[ℂ] E)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : Summable (fun p : ι × ι => ‖⟪b p.1, A (b p.2)⟫_ℂ‖ ^ 2))
    (hB : Summable (fun p : ι × ι => ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2))
    (ha' : (∑' p : ι × ι, ‖⟪b p.1, A (b p.2)⟫_ℂ‖ ^ 2) ≤ a ^ 2)
    (hc' : (∑' p : ι × ι, ‖⟪b p.2, B (b p.1)⟫_ℂ‖ ^ 2) ≤ c ^ 2) :
    ‖∑' i, ⟪b i, A (B (b i))⟫_ℂ‖ ≤ a * c := by
  let f : lp (fun _ : ι × ι => ℂ) 2 :=
    ⟨_, memℓp_gen (by simpa using hA)⟩
  let g : lp (fun _ : ι × ι => ℂ) 2 :=
    ⟨_, memℓp_gen (by simpa using hB)⟩
  have hf : ‖f‖ ≤ a := lp.norm_le_of_tsum_le (by norm_num) ha (by simpa [f] using ha')
  have hg : ‖g‖ ≤ c := lp.norm_le_of_tsum_le (by norm_num) hc (by simpa [g] using hc')
  have hh := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by simpa using Real.HolderConjugate.two_two) f g
  rw [(markedHilbertParseval b A B hA hB).2]
  calc
    _ ≤ ∑' p : ι × ι, ‖f p‖ * ‖g p‖ := by
      exact (norm_tsum_le_tsum_norm (by simpa [f, g, norm_mul] using hh.1)).trans
        (by simp [f, g, norm_mul])
    _ ≤ ‖f‖ * ‖g‖ := hh.2
    _ ≤ a * c := mul_le_mul hf hg (norm_nonneg _) ha

#print axioms markedHilbertTraceBound
end YangMills.PurityGap
