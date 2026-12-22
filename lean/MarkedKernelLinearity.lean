import MarkedSlabOperator

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedKernelSub (K J : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J)
    (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b)
    (db : ∀ z, ‖K z - J z‖ ≤ d) :
    markedComplexKernelOp μ K hK a ha ka - markedComplexKernelOp μ J hJ b hb jb =
      markedComplexKernelOp μ (fun z => K z - J z) (hK.sub hJ) d hd db := by
  ext f : 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (markedComplexKernelOp μ K hK a ha ka f)
      (markedComplexKernelOp μ J hJ b hb jb f),
    markedComplexKernelOp_rep μ K hK a ha ka f,
    markedComplexKernelOp_rep μ J hJ b hb jb f,
    markedComplexKernelOp_rep μ (fun z => K z - J z) (hK.sub hJ) d hd db f] with x hs hk hj he
  change _ = (markedComplexKernelOp μ (fun z => K z - J z) (hK.sub hJ) d hd db f) x
  simp only [ContinuousLinearMap.sub_apply]
  rw [hs, Pi.sub_apply, hk, hj, he]
  unfold markedComplexRow
  rw [← integral_sub (markedComplexIntegrableRow μ K hK a ka f x)
    (markedComplexIntegrableRow μ J hJ b jb f x)]
  simp_rw [sub_mul]

#print axioms markedKernelSub
end YangMills.PurityGap

namespace YangMills.PurityGap

variable {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedKernelFiniteRank (K : X × X → ℂ) (hK : Measurable K)
    (c : ℝ) (hc : 0 ≤ c) (hb : ∀ z, ‖K z‖ ≤ c)
    (s : Finset I) (u v : I → Lp ℂ 2 μ)
    (he : ∀ᵐ z ∂μ.prod μ, K z = ∑ i ∈ s, u i z.1 * star (v i z.2)) :
    markedComplexKernelOp μ K hK c hc hb = ∑ i ∈ s, InnerProductSpace.rankOne ℂ (u i) (v i) := by
  classical
  ext f : 1
  apply Lp.ext
  simp only [ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]
  have hs : ∀ᵐ x ∂μ, ∀ i ∈ s,
      (inner ℂ (v i) f • u i) x = inner ℂ (v i) f * u i x :=
    (ae_ball_iff s.countable_toSet).2 fun i _ => Lp.coeFn_smul _ _
  filter_upwards [markedComplexKernelOp_rep μ K hK c hc hb f,
    Lp.coeFn_fun_finsetSum s (fun i => inner ℂ (v i) f • u i), hs,
    Measure.ae_ae_of_ae_prod he] with x hx hsum hsm hrow
  rw [hx, hsum, Finset.sum_congr rfl hsm]
  unfold markedComplexRow
  calc
    _ = ∫ y, (∑ i ∈ s, u i x * star (v i y)) * f y ∂μ :=
      integral_congr_ae (hrow.mono fun y hy => by rw [hy])
    _ = _ := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul, L2.inner_def]
        simp [RCLike.inner_apply, mul_comm]
      · intro i hi
        simpa [RCLike.inner_apply, mul_comm, mul_left_comm] using
          (L2.integrable_inner (𝕜 := ℂ) (v i) f).const_mul (u i x)

#print axioms markedKernelFiniteRank
end YangMills.PurityGap
