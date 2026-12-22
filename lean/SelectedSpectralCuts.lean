import MinmaxUpper
import PositiveSpectralSelection
import SpectralBasisRayleigh
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section
open scoped InnerProductSpace
open Set
namespace YangMills.PurityGap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (B : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (eig : ι → ℝ)
  (hf : ∀ t > 0, {i | t ≤ eig i}.Finite)
  (he : ∀ i, T (B i) = eig i • B i)

theorem mem_selectedThrough {i : ι} (k : ℕ) :
    i ∈ selectedThrough eig hf k ↔
      ∃ n < k, nextPositive eig hf (selectedThrough eig hf n) = some i := by
  induction k with
  | zero => simp [selectedThrough]
  | succ k ih =>
    constructor
    · intro h
      rcases h with h | h
      · obtain ⟨n,hn,hh⟩ := ih.mp h
        exact ⟨n, Nat.lt_succ_of_lt hn, hh⟩
      · exact ⟨k,Nat.lt_succ_self k,h⟩
    · rintro ⟨n,hn,h⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | heq
      · exact Or.inl (ih.mpr ⟨n,hlt,h⟩)
      · subst n
        exact Or.inr h

def selectedSpan (k : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (B '' selectedThrough eig hf k)

theorem finite_selectedThrough (k : ℕ) : (selectedThrough eig hf k).Finite := by
  classical
  induction k with
  | zero => exact finite_empty
  | succ k ih =>
    change (selectedThrough eig hf k ∪
      {i | nextPositive eig hf (selectedThrough eig hf k) = some i}).Finite
    apply ih.union
    cases h : nextPositive eig hf (selectedThrough eig hf k) with
    | none => simp [h]
    | some j => simpa [h,eq_comm] using finite_singleton j

theorem finiteDimensional_selectedSpan (k : ℕ) : FiniteDimensional ℝ (selectedSpan B eig hf k) := by
  unfold selectedSpan
  exact FiniteDimensional.span_of_finite ℝ ((finite_selectedThrough eig hf k).image B)

include he in
theorem selectedComplementRayleigh (k : ℕ) (x : H) (hx : x ∈ (selectedSpan B eig hf k)ᗮ) :
    inner ℝ x (T x) ≤ paddedEigenvalue eig hf k * ‖x‖^2 := by
  apply basisRayleighUpper B T eig he (selectedThrough eig hf k)
  · intro j hj
    unfold paddedEigenvalue
    cases h : nextPositive eig hf (selectedThrough eig hf k) with
    | none => exact nextPositive_none eig hf h j hj
    | some i => exact (nextPositive_some eig hf h).2.2 j hj
  · intro i hi
    have hm : B i ∈ selectedSpan B eig hf k := Submodule.subset_span (Set.mem_image_of_mem B hi)
    exact Submodule.inner_right_of_mem_orthogonal hm hx

include he in
theorem selectedSpanRayleigh (k : ℕ) (x : H) (hx : x ∈ selectedSpan B eig hf (k+1)) :
    paddedEigenvalue eig hf k * ‖x‖^2 ≤ inner ℝ x (T x) := by
  have ht := ((B.hasSum_repr x).mapL T).mapL (innerSL ℝ x)
  have ht' : HasSum (fun i => (inner ℝ x (B i) * inner ℝ (B i) x) * eig i)
      (inner ℝ x (T x)) := by
    change HasSum (fun i => innerSL ℝ x (T (B.repr x i • B i)))
      (innerSL ℝ x (T x)) at ht
    have hh : (fun i => innerSL ℝ x (T (B.repr x i • B i))) =
        (fun i => (inner ℝ x (B i) * inner ℝ (B i) x) * eig i) := by
      funext i
      rw [map_smul, he, innerSL_apply_apply, inner_smul_right, inner_smul_right, B.repr_apply_apply]
      ring
    rw [hh, innerSL_apply_apply] at ht
    exact ht
  have hnorm := (B.hasSum_inner_mul_inner x x).mul_right (paddedEigenvalue eig hf k)
  rw [real_inner_self_eq_norm_sq, mul_comm] at hnorm
  refine hasSum_le (fun i => ?_) hnorm ht'
  by_cases hi : i ∈ selectedThrough eig hf (k+1)
  · obtain ⟨n,hn,hpick⟩ := (mem_selectedThrough eig hf (k+1)).mp hi
    have hh := paddedEigenvalue_antitone eig hf (Nat.le_of_lt_succ hn)
    have hni : paddedEigenvalue eig hf n = eig i := by simp [paddedEigenvalue,hpick]
    rw [hni] at hh
    exact mul_le_mul_of_nonneg_left hh (by rw [real_inner_comm x (B i)]; exact mul_self_nonneg _)
  · have hker : selectedSpan B eig hf (k+1) ≤ (innerₛₗ ℝ (B i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact B.orthonormal.inner_eq_zero (fun h => hi (h ▸ hj))
    have hz : inner ℝ (B i) x = 0 := hker hx
    rw [hz,mul_zero,zero_mul,zero_mul]

theorem finrank_selectedSpan_of_positive (k : ℕ) (hpos : 0 < paddedEigenvalue eig hf k) :
    Module.finrank ℝ (selectedSpan B eig hf (k+1)) = k+1 := by
  classical
  have pick (n : Fin (k+1)) :
      ∃ i, nextPositive eig hf (selectedThrough eig hf n) = some i := by
    have hn : 0 < paddedEigenvalue eig hf n :=
      hpos.trans_le (paddedEigenvalue_antitone eig hf (Nat.le_of_lt_succ n.isLt))
    cases h : nextPositive eig hf (selectedThrough eig hf n) with
    | none => simpa [paddedEigenvalue,h] using hn
    | some i => exact ⟨i,rfl⟩
  let f : Fin (k+1) → ι := fun n => (pick n).choose
  have hpick (n : Fin (k+1)) :
      nextPositive eig hf (selectedThrough eig hf n) = some (f n) := (pick n).choose_spec
  have hinj : Function.Injective f := by
    intro n m h
    rcases lt_trichotomy n m with hn | heq | hm
    · exact (picks_ne_of_lt eig hf hn (hpick n) (hpick m) h).elim
    · exact heq
    · exact (picks_ne_of_lt eig hf hm (hpick m) (hpick n) h.symm).elim
  have hr : Set.range f = selectedThrough eig hf (k+1) := by
    ext i
    rw [mem_selectedThrough]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n,n.isLt,hpick n⟩
    · rintro ⟨n,hn,hi⟩
      exact ⟨⟨n,hn⟩,Option.some.inj ((hpick ⟨n,hn⟩).symm.trans hi)⟩
  have hR : Set.range (B ∘ f) = B '' selectedThrough eig hf (k+1) := by
    rw [← hr,Set.range_comp]
  unfold selectedSpan
  rw [← hR, finrank_span_eq_card (B.orthonormal.linearIndependent.comp f hinj), Fintype.card_fin]

include he in
theorem compareSelectedEigenvalues {ι' : Type*} (B' : HilbertBasis ι' ℝ H) (A : H →L[ℝ] H)
    (eig' : ι' → ℝ) (hf' : ∀ t > 0, {i | t ≤ eig' i}.Finite)
    (he' : ∀ i, A (B' i) = eig' i • B' i)
    (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (perturb : ∀ x : H, inner ℝ x (A x) ≤ inner ℝ x (T x) + δ * ‖x‖^2) :
    paddedEigenvalue eig' hf' k ≤ paddedEigenvalue eig hf k + δ := by
  have hn : 0 ≤ paddedEigenvalue eig hf k := by
    unfold paddedEigenvalue
    cases h : nextPositive eig hf (selectedThrough eig hf k) with
    | none => exact le_rfl
    | some i => exact (nextPositive_some eig hf h).2.1.le
  by_cases ha : 0 < paddedEigenvalue eig' hf' k
  · let W := selectedSpan B' eig' hf' (k+1)
    have hd : k < Module.finrank ℝ W := by
      change k < Module.finrank ℝ (selectedSpan B' eig' hf' (k+1))
      rw [finrank_selectedSpan_of_positive B' eig' hf' k ha]
      exact Nat.lt_succ_self k
    let u : Fin k → H := fun n =>
      (nextPositive eig hf (selectedThrough eig hf n)).elim 0 B
    let L : Fin k → H →ₗ[ℝ] ℝ := fun n => innerₛₗ ℝ (u n)
    obtain ⟨x,hx,hxorth⟩ := exists_nonzero_in_orthogonal_cut W k L hd
    have hk : selectedSpan B eig hf k ≤ (innerₛₗ ℝ (x : H)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨n,hn',hp⟩ := (mem_selectedThrough eig hf k).mp hi
      have hh := hxorth ⟨n,hn'⟩
      change inner ℝ ((nextPositive eig hf (selectedThrough eig hf n)).elim 0 B) (x : H) = 0 at hh
      rw [hp] at hh
      change inner ℝ (x : H) (B i) = 0
      rw [real_inner_comm]
      exact hh
    have ho : (x : H) ∈ (selectedSpan B eig hf k)ᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      rw [real_inner_comm]
      exact hk hy
    have hhead := selectedSpanRayleigh B' A eig' hf' he' k (x : H) x.property
    have htail := selectedComplementRayleigh B T eig hf he k (x : H) ho
    have hxH : (x : H) ≠ 0 := fun h => hx (Subtype.ext h)
    apply le_of_mul_le_mul_right ?_ (sq_pos_of_pos (norm_pos_iff.mpr hxH))
    rw [add_mul]
    exact hhead.trans ((perturb x).trans (add_le_add_left htail _))
  · exact (le_of_not_gt ha).trans (add_nonneg hn hδ)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.selectedComplementRayleigh
#print axioms YangMills.PurityGap.selectedSpanRayleigh
#print axioms YangMills.PurityGap.finiteDimensional_selectedSpan

#print axioms YangMills.PurityGap.finrank_selectedSpan_of_positive

#print axioms YangMills.PurityGap.compareSelectedEigenvalues
