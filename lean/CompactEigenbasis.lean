import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace
open Set Filter
namespace YangMills.PurityGap

universe u v
variable {𝕜 : Type u} {H : Type v} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H]

theorem assembleHilbertBasis {I : Type*} (K : I → Submodule 𝕜 H)
    (ortho : OrthogonalFamily 𝕜 (fun i => K i) (fun i => (K i).subtypeₗᵢ))
    (complete : (⨆ i, K i)ᗮ = ⊥)
    {J : I → Type*} (b : ∀ i, HilbertBasis (J i) 𝕜 (K i)) :
    ∃ B : HilbertBasis (Σ i, J i) 𝕜 H, ∀ i j, B ⟨i,j⟩ = (b i j : H) := by
  classical
  let v : (Σ i, J i) → H := fun w => b w.1 w.2
  have hv : Orthonormal 𝕜 v := by
    refine ⟨fun p => (b p.1).orthonormal.norm_eq_one p.2, ?_⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases hI : i = i'
    · subst i'
      exact (b i).orthonormal.inner_eq_zero (fun hh => h (by cases hh; rfl))
    · exact ortho hI (b i j) (b i' j')
  let M := Submodule.span 𝕜 (Set.range v)
  have incl (i : I) : K i ≤ M.topologicalClosure := by
    intro x hx
    let y : K i := ⟨x,hx⟩
    have Hsum := ((b i).hasSum_repr y).mapL (K i).subtypeL
    apply mem_closure_of_tendsto Hsum
    refine Eventually.of_forall fun s => ?_
    apply Submodule.sum_mem
    intro j hj
    change (↑((b i).repr y j • b i j) : H) ∈ M
    change (b i).repr y j • (b i j : H) ∈ M
    exact M.smul_mem _ (Submodule.subset_span ⟨⟨i,j⟩,rfl⟩)
  have hM : Mᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure]
    exact le_antisymm ((Submodule.orthogonal_le (iSup_le incl)).trans_eq complete) bot_le
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hM, fun i j => ?_⟩
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hM) ⟨i,j⟩

theorem compactSymmetricEigenbasis (T : H →L[𝕜] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (J : 𝕜 → Type v) (B : HilbertBasis (Σ i, J i) 𝕜 H),
      ∀ p : (Σ i, J i), T (B p) = p.1 • B p := by
  classical
  let K (i : 𝕜) := Module.End.eigenspace T.toLinearMap i
  have hb (i : 𝕜) : ∃ (s : Set (K i)) (b : HilbertBasis s 𝕜 (K i)), True := by
    letI : IsClosed (K i : Set H) := ContinuousLinearMap.isClosed_eigenspace T i
    obtain ⟨s,b,_⟩ := exists_hilbertBasis 𝕜 (K i)
    exact ⟨s,b,trivial⟩
  choose J b _ using hb
  obtain ⟨B,hB⟩ := assembleHilbertBasis K hs.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs) b
  refine ⟨fun i => J i,B,?_⟩
  rintro ⟨i,j⟩
  rw [hB i j]
  exact Module.End.mem_eigenspace_iff.mp (b i j).property

theorem compactPositiveEigenbasis {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x : E, 0 ≤ inner ℝ x (T x)) :
    ∃ (J : ℝ → Type v) (B : HilbertBasis (Σ i, J i) ℝ E),
      ∀ p : (Σ i, J i), 0 ≤ p.1 ∧ T (B p) = p.1 • B p := by
  obtain ⟨J,B,hB⟩ := compactSymmetricEigenbasis T hc hs
  refine ⟨J,B,fun p => ⟨?_,hB p⟩⟩
  have hh := hp (B p)
  rwa [hB p, inner_smul_right, real_inner_self_eq_norm_sq,
    B.orthonormal.norm_eq_one p, one_pow, mul_one] at hh

end YangMills.PurityGap
#print axioms YangMills.PurityGap.assembleHilbertBasis
#print axioms YangMills.PurityGap.compactSymmetricEigenbasis

#print axioms YangMills.PurityGap.compactPositiveEigenbasis
