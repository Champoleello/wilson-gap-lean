import CompactEigenbasis
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace
open Set
namespace YangMills.PurityGap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finiteEigenbasisAbove (B : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (eig : ι → ℝ)
    (he : ∀ i, T (B i) = eig i • B i) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ eig i}.Finite := by
  classical
  let I := {i | ε ≤ eig i}
  let S := (T : H → H) '' Metric.closedBall 0 1
  have ht : TotallyBounded S := (hc.isCompact_closure_image_closedBall 1).totallyBounded.subset
    subset_closure
  obtain ⟨C, _, hC, hcover⟩ := Metric.finite_approx_of_totallyBounded ht (ε/3) (by linarith)
  have pick (i : I) : ∃ c : C, dist (T (B i)) c < ε/3 := by
    have hi : T (B i) ∈ S := by
      refine ⟨B i, ?_, rfl⟩
      simp [Metric.mem_closedBall, dist_zero_right, B.orthonormal.norm_eq_one]
    obtain ⟨c,hc,hd⟩ := mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨c,hc⟩,hd⟩
  let f : I → C := fun i => (pick i).choose
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hb : (i : ι) ≠ (j : ι) := fun h => hne (Subtype.ext h)
    have hsmall : dist (T (B i)) (T (B j)) < ε := by
      have hdi := (pick i).choose_spec
      have hdj := (pick j).choose_spec
      change dist (T (B i)) (f i) < ε/3 at hdi
      change dist (T (B j)) (f j) < ε/3 at hdj
      rw [← hij, dist_comm] at hdj
      linarith [dist_triangle (T (B i)) (f i : H) (T (B j))]
    have hsq : (dist (T (B i)) (T (B j)))^2 = (eig i)^2 + (eig j)^2 := by
      rw [dist_eq_norm, he, he, norm_sub_sq_real, inner_smul_left, inner_smul_right,
        B.orthonormal.inner_eq_zero hb]
      simp [norm_smul, B.orthonormal.norm_eq_one, sq_abs]
    have hi : ε ≤ eig i := i.property
    have hj : ε ≤ eig j := j.property
    have hil := pow_le_pow_left₀ hε.le hi 2
    have hjl := pow_le_pow_left₀ hε.le hj 2
    have hsl := pow_lt_pow_left₀ hsmall dist_nonneg (by decide : 2 ≠ 0)
    nlinarith
  letI : Finite C := finite_coe_iff.mpr hC
  exact finite_coe_iff.mp (Finite.of_injective f hinj)

universe u

theorem compactPositiveFiniteMultiplicity {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x : E, 0 ≤ inner ℝ x (T x)) :
    ∃ (J : ℝ → Type u) (B : HilbertBasis (Σ i, J i) ℝ E),
      (∀ p : (Σ i, J i), 0 ≤ p.1 ∧ T (B p) = p.1 • B p) ∧
      ∀ ε > 0, {p : (Σ i, J i) | ε ≤ p.1}.Finite := by
  obtain ⟨J,B,hB⟩ := compactPositiveEigenbasis T hc hs hp
  exact ⟨J,B,hB,fun _ hε => finiteEigenbasisAbove B T hc (fun p => p.1)
    (fun p => (hB p).2) hε⟩

end YangMills.PurityGap
#print axioms YangMills.PurityGap.finiteEigenbasisAbove

#print axioms YangMills.PurityGap.compactPositiveFiniteMultiplicity
