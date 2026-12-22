import PurityGapWilsonOperatorLimitV7

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
include hβ

theorem continuous_publicWilsonKernel_joint :
    Continuous (fun z : WilsonSlice g L × WilsonSlice g L =>
      publicWilsonKernel β haar z.1 z.2) :=
  (WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar).continuous
    (Eventually.of_forall (continuous_wilsonTaylorTrunc_joint β hβ haar)).frequently

theorem wilsonTransferOp_rep (f : WilsonHilbert g L haar) :
    (fun x => (wilsonTransferOp (L := L) β hβ haar f) x) =ᵐ[wilsonSpatialHaar haar]
      (fun x => ∫ y, publicWilsonKernel β haar x y * f y ∂(wilsonSpatialHaar haar)) := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  let Tn := wilsonTruncOp (L := L) β haar
  let T := wilsonTransferOp (L := L) β hβ haar
  have heval : Continuous (fun A : WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar => A f) :=
    continuous_id.clm_apply continuous_const
  have hL : Tendsto (fun n => Tn n f) atTop (𝓝 (T f)) :=
    (heval.tendsto T).comp (wilsonTransferOp_tendsto (L := L) β hβ haar)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  let row : ℕ → WilsonSlice g L → ℝ :=
    fun n x => ∫ y, WilsonTaylorTrunc β haar n x y * f y ∂μ
  let limitRow : WilsonSlice g L → ℝ := fun x => ∫ y, publicWilsonKernel β haar x y * f y ∂μ
  have hr (x : WilsonSlice g L) : Tendsto (fun n => row n x) atTop (𝓝 (limitRow x)) := by
    have hu := Metric.tendstoUniformly_iff.mp
      (WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar)
    have hmul {K : WilsonSlice g L → ℝ} (hc : Continuous K) :
        Integrable (fun y => K y * f y) μ := by
      obtain ⟨C,hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
      exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul hc.aestronglyMeasurable
        (Eventually.of_forall fun y => hC _ ⟨y,rfl⟩)
    have hcxy : Continuous (fun y : WilsonSlice g L => (x,y)) := continuous_const.prodMk continuous_id
    have hI := hmul ((continuous_publicWilsonKernel_joint (L := L) β hβ haar).comp hcxy)
    have hJ (n : ℕ) : Integrable (fun y => WilsonTaylorTrunc β haar n x y * f y) μ := by
      apply hmul (K := fun y : WilsonSlice g L => WilsonTaylorTrunc β haar n x y)
      simp_rw [WilsonTaylorTrunc_features β hβ]
      exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_WilsonTaylorFeature β haar d w)
    apply Metric.tendsto_atTop.2
    intro ε hε
    let δ := ε / (2 * (‖f‖ + 1))
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu δ hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hsub := integral_sub (hJ n) hI
    change (∫ y, WilsonTaylorTrunc β haar n x y * f y - publicWilsonKernel β haar x y * f y ∂μ) =
      row n x - limitRow x at hsub
    rw [← hsub]
    have heq : (fun y => WilsonTaylorTrunc β haar n x y * f y - publicWilsonKernel β haar x y * f y) =
        fun y => (WilsonTaylorTrunc β haar n x y - publicWilsonKernel β haar x y) * f y := by
      funext y
      ring
    rw [heq]
    apply lt_of_le_of_lt (kernelRowL2Bound μ _ δ hδ.le ?_ f x)
    · unfold δ
      rw [div_mul_eq_mul_div₀]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [mul_pos hε (by linarith [norm_nonneg f] : 0 < ‖f‖ + 2)]
    · intro a b
      have hh := hN n hn (a,b)
      rw [Real.dist_eq, abs_sub_comm] at hh
      simpa only [Real.norm_eq_abs] using hh.le
  have hrep : ∀ᵐ x ∂μ, ∀ n : ℕ, (Tn n f) x = row n x :=
    ae_all_iff.2 (fun n => wilsonTruncOp_rep β hβ haar n f)
  filter_upwards [hae, hrep] with x hx hxe
  have hy : Tendsto (fun i => (Tn (ns i) f) x) atTop (𝓝 (limitRow x)) := by
    simp_rw [hxe]
    exact (hr x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hx hy

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonTransferOp_rep
