import MarkedWilsonFiniteTrace
import MarkedConvolutionError

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace YangMills.PurityGap
set_option maxHeartbeats 4000000

theorem markedWilsonTraceLimit {ι : Type*} {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := L) haar)))
    (K : WilsonSlice g L × WilsonSlice g L → ℂ) (hK : Measurable K)
    (a : ℝ) (ha : 0 ≤ a) (ka : ∀ z, ‖K z‖ ≤ a)
    (M : ℝ) (hM : 0 ≤ M)
    (j : ∀ z : WilsonSlice g L × WilsonSlice g L, ‖(publicWilsonKernel β haar z.1 z.2 : ℂ)‖ ≤ M)
    (hm : Measurable (fun z : WilsonSlice g L × WilsonSlice g L => (publicWilsonKernel β haar z.1 z.2 : ℂ)))
    (hmN : ∀ N, Measurable (fun z : WilsonSlice g L × WilsonSlice g L =>
      (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ))) :
    let μ : Measure (WilsonSlice g L) := Measure.pi fun _ => haar
    let J : WilsonSlice g L × WilsonSlice g L → ℂ := fun z => (publicWilsonKernel β haar z.1 z.2 : ℂ)
    let C := markedConvolution μ J J
    let A := markedComplexKernelOp μ K hK a ha ka
    let B := markedComplexKernelOp μ C (markedConvolutionMeasurable μ J J hm hm)
      (M*M) (mul_nonneg hM hM) (markedConvolutionBound μ J J M M hM hM j j)
    markedDiagonal μ e A B = ∫ z : WilsonSlice g L × WilsonSlice g L, K z * C (z.2,z.1) ∂μ.prod μ := by
  dsimp only
  let μ := wilsonSpatialHaar (L := L) haar
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let J : WilsonSlice g L × WilsonSlice g L → ℂ := fun z => (publicWilsonKernel β haar z.1 z.2 : ℂ)
  let C := markedConvolution μ J J
  let A := markedComplexKernelOp μ K hK a ha ka
  let B := markedComplexKernelOp μ C (markedConvolutionMeasurable μ J J hm hm)
      (M*M) (mul_nonneg hM hM) (markedConvolutionBound μ J J M M hM hM j j)
  let Z := markedDiagonal μ e A B
  let I := ∫ z : WilsonSlice g L × WilsonSlice g L, K z * C (z.2,z.1) ∂μ.prod μ
  change Z = I
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_not_gt
  intro hgt
  let δ := ‖Z-I‖ / 2
  have hδ : 0 < δ := div_pos hgt (by norm_num)
  let k := ‖(markedKernelMem μ K hK a ka).toLp K‖
  let d := min 1 (δ / ((k+a+1)*(2*M+1)))
  have hd : 0 < d := by dsimp [d,k]; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ δ / ((k+a+1)*(2*M+1)) := min_le_right _ _
  obtain ⟨N,hN⟩ := ((Metric.tendstoUniformly_iff.mp
    (WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar)) d hd).exists
  let JN : WilsonSlice g L × WilsonSlice g L → ℂ :=
    fun z => (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ)
  let CN := markedConvolution μ JN JN
  have diff (z) : ‖J z - JN z‖ ≤ d := by
    change ‖(publicWilsonKernel β haar z.1 z.2 : ℂ) - (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ)‖ ≤ d
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Real.dist_eq, abs_sub_comm] using (hN z).le
  have jb (z) : ‖JN z‖ ≤ M+d := by
    have ht := norm_add_le (JN z-J z) (J z)
    rw [sub_add_cancel, norm_sub_rev] at ht
    exact ht.trans ((add_le_add (diff z) (j z)).trans_eq (add_comm _ _))
  have hMd := add_nonneg hM hd.le
  let BN := markedComplexKernelOp μ CN (markedConvolutionMeasurable μ JN JN (hmN N) (hmN N))
    ((M+d)*(M+d)) (mul_nonneg hMd hMd)
    (markedConvolutionBound μ JN JN (M+d) (M+d) hMd hMd jb jb)
  let IN := ∫ z : WilsonSlice g L × WilsonSlice g L, K z * CN (z.2,z.1) ∂μ.prod μ
  have ht : markedDiagonal μ e A BN = IN :=
    markedWilsonTaylorSquareTrace β hβ haar N e K hK a ha ka (hmN N) (M+d) hMd jb
  let q := d*M+(M+d)*d
  have hq : 0 ≤ q := add_nonneg (mul_nonneg hd.le hM) (mul_nonneg hMd hd.le)
  have eC (z) : ‖C z-CN z‖ ≤ q :=
    markedConvolutionError μ J J JN JN hm hm (hmN N) (hmN N) M M (M+d) (M+d) d d
      hM hM hMd hMd j j jb jb diff diff z
  have tr : ‖Z-IN‖ ≤ k*q := by
    rw [← ht]
    exact markedKernelTraceDifference μ e K C CN hK _ _ a (M*M) ((M+d)*(M+d)) q
      ha (mul_nonneg hM hM) (mul_nonneg hMd hMd) hq ka _ _ eC
  have intBound (F : (WilsonSlice g L × WilsonSlice g L) → ℂ) (hF : Measurable F)
      (b : ℝ) (hb : 0 ≤ b) (hFb : ∀ z, ‖F z‖ ≤ b) :
      Integrable (fun z => K z * F (z.2,z.1)) (μ.prod μ) := by
    refine (integrable_const (a*b)).mono' ((hK.mul (hF.comp measurable_swap)).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖K z * F (z.2,z.1)‖ ≤ a*b
    rw [norm_mul]
    exact mul_le_mul (ka z) (hFb _) (norm_nonneg _) ha
  have itr : ‖IN-I‖ ≤ a*q := by
    unfold IN I
    rw [← integral_sub
      (intBound CN (markedConvolutionMeasurable μ JN JN (hmN N) (hmN N)) _ (mul_nonneg hMd hMd)
        (markedConvolutionBound μ JN JN _ _ hMd hMd jb jb))
      (intBound C (markedConvolutionMeasurable μ J J hm hm) _ (mul_nonneg hM hM)
        (markedConvolutionBound μ J J M M hM hM j j))]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ.prod μ)
      (Eventually.of_forall fun z => show ‖K z * CN (z.2,z.1) - K z * C (z.2,z.1)‖ ≤ a*q by
        rw [← mul_sub, norm_mul, norm_sub_rev]
        exact mul_le_mul (ka z) (eC _) (norm_nonneg _) ha))
  have hka : 0 ≤ k+a := add_nonneg (norm_nonneg _) ha
  have hq' : q ≤ d*(2*M+1) := by dsimp [q]; nlinarith [mul_le_mul_of_nonneg_left hd1 hd.le]
  have hden : 0 < (k+a+1)*(2*M+1) := by positivity
  have hlast := (le_div_iff₀ hden).mp hd2
  have hcomb : (k+a)*q ≤ δ := by
    calc
      _ ≤ (k+a)*(d*(2*M+1)) := mul_le_mul_of_nonneg_left hq' hka
      _ ≤ d*((k+a+1)*(2*M+1)) := by
        nlinarith [mul_nonneg hd.le (show 0 ≤ 2*M+1 by positivity)]
      _ ≤ _ := hlast
  have hf : ‖Z-I‖ ≤ δ := calc
    ‖Z-I‖ = ‖(Z-IN)+(IN-I)‖ := by congr 1; ring
    _ ≤ ‖Z-IN‖+‖IN-I‖ := norm_add_le _ _
    _ ≤ k*q+a*q := add_le_add tr itr
    _ = (k+a)*q := by ring
    _ ≤ δ := hcomb
  dsimp [δ] at hf
  linarith

#print axioms markedWilsonTraceLimit
end YangMills.PurityGap
