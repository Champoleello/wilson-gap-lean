import PurityGapWilsonOperatorTruncV2
import PurityGapWilsonUniformV4

set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]

include hβ

theorem continuous_wilsonTaylorTrunc_joint (N : ℕ) :
    Continuous (fun z : WilsonSlice g L × WilsonSlice g L =>
      WilsonTaylorTrunc β haar N z.1 z.2) := by
  classical
  simp_rw [WilsonTaylorTrunc_features β hβ]
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
    ((continuous_WilsonTaylorFeature β haar d w).comp continuous_fst).mul
      ((continuous_WilsonTaylorFeature β haar d w).comp continuous_snd)

theorem wilsonTruncOp_sub_norm (M N : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hK : ∀ x y : WilsonSlice g L,
      ‖WilsonTaylorTrunc β haar M x y - WilsonTaylorTrunc β haar N x y‖ ≤ ε) :
    ‖wilsonTruncOp (L := L) β haar M - wilsonTruncOp β haar N‖ ≤ ε := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  apply kernelOperatorNormLE μ _ (fun x y => WilsonTaylorTrunc β haar M x y -
    WilsonTaylorTrunc β haar N x y) ε hε hK
  intro f
  have hint (P : ℕ) (x : WilsonSlice g L) :
      Integrable (fun y => WilsonTaylorTrunc β haar P x y * f y) μ := by
    have hc : Continuous (fun y : WilsonSlice g L => WilsonTaylorTrunc β haar P x y) := by
      simp_rw [WilsonTaylorTrunc_features β hβ]
      exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_WilsonTaylorFeature β haar d w)
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hC _ ⟨y,rfl⟩)
  let a := wilsonTruncOp (L := L) β haar M f
  let b := wilsonTruncOp (L := L) β haar N f
  change (fun x => (a - b) x) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub a b, wilsonTruncOp_rep β hβ haar M f,
    wilsonTruncOp_rep β hβ haar N f] with x hxa hxM hxN
  change (a - b) x = a x - b x at hxa
  change a x = _ at hxM
  change b x = _ at hxN
  have hsub := integral_sub (hint M x) (hint N x)
  change (∫ y, WilsonTaylorTrunc β haar M x y * f y -
    WilsonTaylorTrunc β haar N x y * f y ∂μ) = _ at hsub
  rw [hxa, hxM, hxN, ← hsub]
  apply integral_congr_ae
  filter_upwards with y
  ring

omit hβ [haar.IsMulLeftInvariant] in
theorem wilsonTruncOp_form_order (N M : ℕ) (hNM : N ≤ M) (f : WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (((wilsonTruncOp (L := L) β haar M - wilsonTruncOp β haar N :
      WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar) f)) := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let s := wilsonFeatureSet g L N
  let t := wilsonFeatureSet g L M
  let φ := wilsonFeatureLp (g := g) (L := L) β haar
  have hst : s ⊆ t := by
    intro w hw
    simp only [s, t, wilsonFeatureSet, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_univ, and_true] at hw ⊢
    exact hw.trans_le hNM
  have hdiff : featureOperator μ t φ - featureOperator μ s φ = featureOperator μ (t \ s) φ := by
    unfold featureOperator
    exact sub_eq_of_eq_add (Finset.sum_sdiff hst).symm
  change 0 ≤ inner ℝ f ((featureOperator μ t φ - featureOperator μ s φ) f)
  rw [hdiff]
  exact featureOperator_positive μ (t \ s) φ f

theorem wilsonTruncOp_cauchy :
    CauchySeq (wilsonTruncOp (L := L) β haar) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hu := Metric.tendstoUniformly_iff.mp
    (WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar) (ε/4) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (wilsonTruncOp_sub_norm β hβ haar m n (ε/2) (by linarith) ?_) (by linarith)
  intro x y
  have ha := hN m hm (x,y)
  have hb := hN n hn (x,y)
  rw [Real.dist_eq] at ha hb
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (publicWilsonKernel β haar x y) _).trans
    (by rw [abs_sub_comm (WilsonTaylorTrunc β haar m x y)]; linarith)

def wilsonTransferOp : WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar :=
  Classical.choose (cauchySeq_tendsto_of_complete (wilsonTruncOp_cauchy (L := L) β hβ haar))

theorem wilsonTransferOp_tendsto :
    Tendsto (wilsonTruncOp (L := L) β haar) atTop (𝓝 (wilsonTransferOp (L := L) β hβ haar)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (wilsonTruncOp_cauchy (L := L) β hβ haar))

theorem wilsonTransferOp_form_order (N : ℕ) (f : WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (((wilsonTransferOp (L := L) β hβ haar - wilsonTruncOp β haar N) :
      WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar) f) := by
  let eval : (WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar) → ℝ :=
    fun A => inner ℝ f ((A - wilsonTruncOp (L := L) β haar N :
      WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar) f)
  have hc : Continuous eval := by
    unfold eval
    exact continuous_const.inner ((continuous_id.sub continuous_const).clm_apply continuous_const)
  have ht := (hc.tendsto _).comp (wilsonTransferOp_tendsto (L := L) β hβ haar)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0 : ℝ))) ht
  exact (eventually_ge_atTop N).mono (fun M hM => wilsonTruncOp_form_order β haar N M hM f)

theorem wilsonTransferOp_norm_error (N : ℕ)
    (hN : dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    ‖wilsonTransferOp (L := L) β hβ haar - wilsonTruncOp β haar N‖ ≤
      (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  let B0 : ℝ := dotEnvelope (g := g) (L := L) β
  let err := fun n : ℕ => B0^n / n.factorial * 2
  obtain ⟨K, hK⟩ := exists_nat_ge (2*B0)
  have hh : 0 ≤ B0 := by unfold B0 dotEnvelope; positivity
  have ht := ((wilsonTransferOp_tendsto (L := L) β hβ haar).sub
    (tendsto_const_nhds (x := wilsonTruncOp (L := L) β haar N))).norm
  have he : Tendsto (fun m => err m + err N) atTop (𝓝 (err N)) := by
    simpa only [zero_add] using (taylorTail_tendsto_zero B0).add_const (err N)
  apply le_of_tendsto_of_tendsto ht he
  filter_upwards [eventually_ge_atTop K] with m hm
  have hc : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM : B0 / ((m+1 : ℕ) : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    linarith
  apply wilsonTruncOp_sub_norm β hβ haar m N (err m + err N) (by unfold err; positivity)
  intro x y
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |WilsonTaylorTrunc β haar m x y - publicWilsonKernel β haar x y| +
        |publicWilsonKernel β haar x y - WilsonTaylorTrunc β haar N x y| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (WilsonTaylorTrunc β haar m x y)]
      exact add_le_add (WilsonTaylorTrunc_uniform_error β hβ haar m hM x y)
        (WilsonTaylorTrunc_uniform_error β hβ haar N hN x y)

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonTruncOp_sub_norm
#print axioms YangMills.PurityGap.wilsonTruncOp_form_order
#print axioms YangMills.PurityGap.wilsonTransferOp_tendsto
#print axioms YangMills.PurityGap.wilsonTransferOp_form_order
#print axioms YangMills.PurityGap.wilsonTransferOp_norm_error

