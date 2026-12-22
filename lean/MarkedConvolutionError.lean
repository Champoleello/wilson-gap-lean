import MarkedKernelComposition
import PurityGapWilsonUniformV4

noncomputable section
open MeasureTheory Filter
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedConvolutionError (K J K' J' : X × X → ℂ)
    (hK : Measurable K) (hJ : Measurable J) (hK' : Measurable K') (hJ' : Measurable J')
    (a b c d ε η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b)
    (kc : ∀ z, ‖K' z‖ ≤ c) (jd : ∀ z, ‖J' z‖ ≤ d)
    (eK : ∀ z, ‖K z - K' z‖ ≤ ε) (eJ : ∀ z, ‖J z - J' z‖ ≤ η)
    (z : X × X) :
    ‖markedConvolution μ K J z - markedConvolution μ K' J' z‖ ≤ ε*b+c*η := by
  have hInt (P Q : X × X → ℂ) (hP : Measurable P) (hQ : Measurable Q)
      (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (bp : ∀ z, ‖P z‖ ≤ p) (bq : ∀ z, ‖Q z‖ ≤ q) :
      Integrable (fun y => P (z.1,y) * Q (y,z.2)) μ := by
    refine (integrable_const (p*q)).mono' ?_ ?_
    · exact ((hP.comp (measurable_const.prodMk measurable_id)).mul
        (hQ.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · filter_upwards with y
      change ‖P (z.1,y) * Q (y,z.2)‖ ≤ p*q
      rw [norm_mul]
      exact mul_le_mul (bp _) (bq _) (norm_nonneg _) hp
  unfold markedConvolution
  rw [← integral_sub (hInt K J hK hJ a b ha hb ka jb)
    (hInt K' J' hK' hJ' c d hc hd kc jd)]
  calc
    _ ≤ ∫ y, ‖K (z.1,y) * J (y,z.2) - K' (z.1,y) * J' (y,z.2)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, ε*b+c*η ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Eventually.of_forall fun y => ?_)
      change ‖K (z.1,y) * J (y,z.2) - K' (z.1,y) * J' (y,z.2)‖ ≤ ε*b+c*η
      rw [show K (z.1,y) * J (y,z.2) - K' (z.1,y) * J' (y,z.2) =
        (K (z.1,y)-K' (z.1,y)) * J (y,z.2) + K' (z.1,y) * (J (y,z.2)-J' (y,z.2)) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (eK _) (jb _) (norm_nonneg _) ((norm_nonneg _).trans (eK (z.1,y)))
      · rw [norm_mul]
        exact mul_le_mul (kc _) (eJ _) (norm_nonneg _) hc
    _ = _ := by simp

theorem markedWilsonTaylorTwoSteps {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (N : ℕ) (hN : dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    let S := Spatial L × Fin 3 → g.image
    let μ : Measure S := Measure.pi fun _ => haar
    let K : S × S → ℂ := fun z => (publicWilsonKernel β haar z.1 z.2 : ℂ)
    let J : S × S → ℂ := fun z => (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ)
    let ε := (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2
    ∀ M : ℝ, 0 ≤ M → (∀ z, ‖K z‖ ≤ M) → Measurable K → Measurable J →
      ∀ z, ‖markedConvolution μ K K z - markedConvolution μ J J z‖ ≤ ε*M+(M+ε)*ε := by
  dsimp only
  intro M hM hbound hK hJ z
  let ε := (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2
  have he : 0 ≤ ε := by dsimp [ε, dotEnvelope]; positivity
  have hd (w : (Spatial L × Fin 3 → g.image) × (Spatial L × Fin 3 → g.image)) :
      ‖(publicWilsonKernel β haar w.1 w.2 : ℂ) - (WilsonTaylorTrunc β haar N w.1 w.2 : ℂ)‖ ≤ ε := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact WilsonTaylorTrunc_uniform_error β hβ haar N hN w.1 w.2
  have hJb (w : (Spatial L × Fin 3 → g.image) × (Spatial L × Fin 3 → g.image)) : ‖(WilsonTaylorTrunc β haar N w.1 w.2 : ℂ)‖ ≤ M+ε := by
    calc
      _ ≤ ‖(publicWilsonKernel β haar w.1 w.2 : ℂ)‖ +
          ‖(publicWilsonKernel β haar w.1 w.2 : ℂ) - (WilsonTaylorTrunc β haar N w.1 w.2 : ℂ)‖ := by
        simpa [sub_neg_eq_add, sub_add_cancel, norm_sub_rev, add_comm] using
          (norm_sub_le ((WilsonTaylorTrunc β haar N w.1 w.2 : ℂ) -
            (publicWilsonKernel β haar w.1 w.2 : ℂ)) (-(publicWilsonKernel β haar w.1 w.2 : ℂ)))
      _ ≤ _ := add_le_add (hbound w) (hd w)
  exact markedConvolutionError _ _ _ _ _ hK hK hJ hJ M M (M+ε) (M+ε) ε ε hM hM
    (add_nonneg hM he) (add_nonneg hM he) hbound hbound hJb hJb hd hd z

#print axioms markedWilsonTaylorTwoSteps
#print axioms markedConvolutionError
end YangMills.PurityGap
