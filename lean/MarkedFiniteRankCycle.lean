import MarkedHaarCoefficient

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace YangMills.PurityGap

variable {X ι J : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedHaarFiniteRankCycle (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ) (s : Finset J)
    (u v : J → Lp ℂ 2 μ)
    (hrep : ∀ j ∈ s, (fun x => (A (u j)) x) =ᵐ[μ] fun x => ∫ y, K x y * u j y ∂μ)
    (hi : ∀ j ∈ s, Integrable
      (fun z : X × X => (star (v j z.1) * K z.1 z.2) * u j z.2) (μ.prod μ)) :
    HasSum (fun i => ⟪b i, A ((∑ j ∈ s, InnerProductSpace.rankOne ℂ (u j) (v j)) (b i))⟫_ℂ)
      (∫ z : X × X, K z.1 z.2 * (∑ j ∈ s, u j z.2 * star (v j z.1)) ∂μ.prod μ) := by
  classical
  have hh (j) (hj : j ∈ s) :=
    markedHaarRankOneCycle μ b A K (u j) (v j) (hrep j hj) (hi j hj)
  have he (j) (hj : j ∈ s) :
      Integrable (fun z : X × X => K z.1 z.2 * (u j z.2 * star (v j z.1))) (μ.prod μ) := by
    convert hi j hj using 1
    ext z
    ring
  simp_rw [ContinuousLinearMap.sum_apply, map_sum, inner_sum, Finset.mul_sum]
  rw [integral_finsetSum s he]
  have hlin (S : Finset J) (f : J → ι → ℂ) (z : J → ℂ)
      (hs : ∀ j ∈ S, HasSum (f j) (z j)) :
      HasSum (fun i => ∑ j ∈ S, f j i) (∑ j ∈ S, z j) := by
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℂ)) 0)
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hs j (Finset.mem_insert_self _ _)).add
        (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  exact hlin s _ _ hh

#print axioms markedHaarFiniteRankCycle
end YangMills.PurityGap
