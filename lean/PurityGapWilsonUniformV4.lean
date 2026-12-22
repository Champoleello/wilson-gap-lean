import PurityGapWilsonTruncatedV2

noncomputable section
open MeasureTheory
open scoped BigOperators Topology
namespace YangMills.PurityGap

theorem pubDefect_nonneg (g : GaugeGroup) (p : g.image) : 0 ≤ pubDefect g p := by
  unfold pubDefect
  have ht : p.val.val.trace.re ≤ ((g.n+1 : ℕ) : ℝ) := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ _ : Fin (g.n+1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Complex.re_le_norm _).trans (entry_norm_bound_of_unitary p.val.property i i)
      _ = _ := by simp
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by simpa using ht))

theorem sliceEnergy_nonneg {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A : Spatial L × Fin 3 → g.image) : 0 ≤ sliceEnergy A := by
  unfold sliceEnergy
  apply Finset.sum_nonneg
  intro x _
  unfold spatialDefect
  exact add_nonneg (add_nonneg (pubDefect_nonneg _ _) (pubDefect_nonneg _ _)) (pubDefect_nonneg _ _)

def dotEnvelope {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ) : ℝ :=
  (β / ((g.n+1 : ℕ) : ℝ)) * (Fintype.card (SliceCoords g L) : ℝ)

theorem WilsonTaylorTrunc_uniform_error {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (N : ℕ) (hN : dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2)
    (A B : Spatial L × Fin 3 → g.image) :
    |publicWilsonKernel β haar A B - WilsonTaylorTrunc β haar N A B| ≤
      (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  let μ : Measure (Spatial L → g.image) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L => haar))
  let p := halfWilson β A * halfWilson β B * Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p, halfWilson]; positivity
  have hhalf (X : Spatial L × Fin 3 → g.image) : halfWilson β X ≤ 1 := by
    unfold halfWilson
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
      (sliceEnergy_nonneg X)) (by norm_num)
  have hp1 : p ≤ 1 := by
    have he : Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity))
    have hh : halfWilson β A * halfWilson β B ≤ 1 :=
      mul_le_one₀ (hhalf A) (by unfold halfWilson; positivity) (hhalf B)
    exact mul_le_one₀ hh (Real.exp_pos _).le he
  let f : (Spatial L → g.image) → ℝ :=
    fun H => (β / ((g.n+1 : ℕ) : ℝ)) * sliceDot A (temporalTranslate H B)
  have hcont : Continuous f := by
    unfold f
    apply Continuous.const_mul
    have hh (H : Spatial L → g.image) :
        sliceDot A (temporalTranslate H B) =
          ∑ w : Fin 1 → SliceCoords g L, tensorSlice 1 A w *
            tensorSlice 1 (temporalTranslate H B) w := by
      simpa only [pow_one] using sliceDot_power A (temporalTranslate H B) 1
    simp_rw [hh]
    exact continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_temporal_tensor 1 B w)
  let t (x : ℝ) : ℝ := ∑ d ∈ Finset.range N, x^d / d.factorial
  have hct : Continuous t := by unfold t; fun_prop
  have hi1 : Integrable (fun H => p * Real.exp (f H)) μ := (continuous_const.mul (Real.continuous_exp.comp hcont) :
      Continuous (fun H => p * Real.exp (f H))).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun H => p * t (f H)) μ := (continuous_const.mul (hct.comp hcont) :
      Continuous (fun H => p * t (f H))).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
  have htrunc (H : Spatial L → g.image) :
      (∑ d ∈ Finset.range N, taylorWeight β g.n d * sliceDot A (temporalTranslate H B)^d) =
        t (f H) := by
    unfold t f taylorWeight
    simp_rw [mul_pow]
    apply Finset.sum_congr rfl
    intro d _
    ring
  unfold publicWilsonKernel WilsonTaylorTrunc
  simp_rw [balancedRibbonWeight_dot, htrunc]
  change |(∫ H, p * Real.exp (f H) ∂μ) - (∫ H, p * t (f H) ∂μ)| ≤ _
  have hsub := integral_sub hi1 hi2
  change (∫ H, p * Real.exp (f H) - p * t (f H) ∂μ) =
    (∫ H, p * Real.exp (f H) ∂μ) - (∫ H, p * t (f H) ∂μ) at hsub
  rw [← hsub, ← Real.norm_eq_abs]
  have hbound := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun H => p * Real.exp (f H) - p * t (f H))
    (C := (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2)
  rw [probReal_univ, mul_one] at hbound
  apply hbound
  filter_upwards with H
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hp0]
  have hx : |f H| ≤ dotEnvelope (g := g) (L := L) β := by
    unfold f dotEnvelope
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (sliceDot_abs_bound A (temporalTranslate H B)) (by positivity)
  have ht := real_exp_range_error _ _ N hx hN
  exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans ht

theorem WilsonTaylorTrunc_shell_psd {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) {I : Type*} [Fintype I]
    (sample : I → (Spatial L × Fin 3 → g.image)) :
    Matrix.PosSemidef (fun i j => WilsonTaylorTrunc β haar (N+1) (sample i) (sample j) -
      WilsonTaylorTrunc β haar N (sample i) (sample j)) := by
  classical
  let X : Matrix (Fin N → SliceCoords g L) I ℝ :=
    fun w i => WilsonTaylorFeature β haar N w (sample i)
  have he : (fun i j => WilsonTaylorTrunc β haar (N+1) (sample i) (sample j) -
      WilsonTaylorTrunc β haar N (sample i) (sample j)) = X.conjTranspose * X := by
    funext i j
    rw [WilsonTaylorTrunc_shell β hβ]
    simp [Matrix.mul_apply, X]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self X

theorem WilsonTaylorTrunc_uniform_tendsto {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    TendstoUniformly (fun N (AB : (Spatial L × Fin 3 → g.image) ×
      (Spatial L × Fin 3 → g.image)) => WilsonTaylorTrunc β haar N AB.1 AB.2)
      (fun AB => publicWilsonKernel β haar AB.1 AB.2) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let B0 : ℝ := dotEnvelope (g := g) (L := L) β
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * B0)
  have ht := (taylorTail_tendsto_zero B0).eventually_lt_const hε
  filter_upwards [ht, Filter.eventually_ge_atTop K] with N hN hNK AB
  have hc : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNK
  have hd : B0 / ((N+1 : ℕ) : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    linarith
  rw [Real.dist_eq]
  exact (WilsonTaylorTrunc_uniform_error β hβ haar N hd AB.1 AB.2).trans_lt hN

theorem WilsonTaylorTrunc_form_order {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {n m : ℕ} (hm : n ≤ m) {I : Type*} [Fintype I]
    (sample : I → (Spatial L × Fin 3 → g.image)) :
    Matrix.PosSemidef (fun i j => WilsonTaylorTrunc β haar m (sample i) (sample j) -
      WilsonTaylorTrunc β haar n (sample i) (sample j)) := by
  classical
  induction hm with
  | refl =>
    convert (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix I I ℝ)) using 1
    ext i j
    simp
  | @step m _ ih =>
    have hh := ih.add (WilsonTaylorTrunc_shell_psd β hβ haar m sample)
    convert hh using 1
    ext i j
    simp only [Matrix.add_apply]
    ring

end YangMills.PurityGap
#print axioms YangMills.PurityGap.WilsonTaylorTrunc_uniform_error
#print axioms YangMills.PurityGap.WilsonTaylorTrunc_shell_psd
#print axioms YangMills.PurityGap.WilsonTaylorTrunc_uniform_tendsto

#print axioms YangMills.PurityGap.WilsonTaylorTrunc_form_order

