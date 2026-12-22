import PurityGapWilsonAnisotropicSpectralTrial
import PurityGapWilsonNormalizeV2

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
include hβ

theorem an_continuous_publicWilsonKernel_joint :
    Continuous (fun z : an_WilsonSlice g L × an_WilsonSlice g L =>
      arKernel β haar z.1 z.2) :=
  (an_WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar).continuous
    (Eventually.of_forall (an_continuous_wilsonTaylorTrunc_joint β hβ haar)).frequently

theorem an_wilsonTransferOp_rep (f : an_WilsonHilbert g L haar) :
    (fun x => (an_wilsonTransferOp (L := L) β hβ haar f) x) =ᵐ[an_wilsonSpatialHaar haar]
      (fun x => ∫ y, arKernel β haar x y * f y ∂(an_wilsonSpatialHaar haar)) := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (an_WilsonSlice g L) := Pi.opensMeasurableSpace
  let Tn := an_wilsonTruncOp (L := L) β haar
  let T := an_wilsonTransferOp (L := L) β hβ haar
  have heval : Continuous (fun A : an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar => A f) :=
    continuous_id.clm_apply continuous_const
  have hL : Tendsto (fun n => Tn n f) atTop (𝓝 (T f)) :=
    (heval.tendsto T).comp (an_wilsonTransferOp_tendsto (L := L) β hβ haar)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  let row : ℕ → an_WilsonSlice g L → ℝ :=
    fun n x => ∫ y, an_WilsonTaylorTrunc β haar n x y * f y ∂μ
  let limitRow : an_WilsonSlice g L → ℝ := fun x => ∫ y, arKernel β haar x y * f y ∂μ
  have hr (x : an_WilsonSlice g L) : Tendsto (fun n => row n x) atTop (𝓝 (limitRow x)) := by
    have hu := Metric.tendstoUniformly_iff.mp
      (an_WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar)
    have hmul {K : an_WilsonSlice g L → ℝ} (hc : Continuous K) :
        Integrable (fun y => K y * f y) μ := by
      obtain ⟨C,hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
      exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul hc.aestronglyMeasurable
        (Eventually.of_forall fun y => hC _ ⟨y,rfl⟩)
    have hcxy : Continuous (fun y : an_WilsonSlice g L => (x,y)) := continuous_const.prodMk continuous_id
    have hI := hmul ((an_continuous_publicWilsonKernel_joint (L := L) β hβ haar).comp hcxy)
    have hJ (n : ℕ) : Integrable (fun y => an_WilsonTaylorTrunc β haar n x y * f y) μ := by
      apply hmul (K := fun y : an_WilsonSlice g L => an_WilsonTaylorTrunc β haar n x y)
      simp_rw [an_WilsonTaylorTrunc_features β hβ]
      exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
        continuous_const.mul (an_continuous_WilsonTaylorFeature β haar d w)
    apply Metric.tendsto_atTop.2
    intro ε hε
    let δ := ε / (2 * (‖f‖ + 1))
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu δ hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hsub := integral_sub (hJ n) hI
    change (∫ y, an_WilsonTaylorTrunc β haar n x y * f y - arKernel β haar x y * f y ∂μ) =
      row n x - limitRow x at hsub
    rw [← hsub]
    have heq : (fun y => an_WilsonTaylorTrunc β haar n x y * f y - arKernel β haar x y * f y) =
        fun y => (an_WilsonTaylorTrunc β haar n x y - arKernel β haar x y) * f y := by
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
    ae_all_iff.2 (fun n => an_wilsonTruncOp_rep β hβ haar n f)
  filter_upwards [hae, hrep] with x hx hxe
  have hy : Tendsto (fun i => (Tn (ns i) f) x) atTop (𝓝 (limitRow x)) := by
    simp_rw [hxe]
    exact (hr x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hx hy

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonTransferOp_rep



noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem an_spatialDefect_temporalTranslate {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (J : ASpatial L → g.image) (A : an_WilsonSlice g L)
    (x : ASpatial L) (i j : Fin 3) :
    arSpatialDefect (an_temporalTranslate J A) x i j = arSpatialDefect A x i j := by
  let xi := x + Pi.single i 1
  let xj := x + Pi.single j 1
  have hc : xj + Pi.single i 1 = xi + Pi.single j 1 := by
    unfold xi xj
    exact add_right_comm _ _ _
  have hp :
      (an_temporalTranslate J A (x,i) * (an_temporalTranslate J A (xi,j) *
        ((an_temporalTranslate J A (xj,i))⁻¹ * (an_temporalTranslate J A (x,j))⁻¹))) =
      J x * (A (x,i) * (A (xi,j) * ((A (xj,i))⁻¹ * (A (x,j))⁻¹))) * (J x)⁻¹ := by
    unfold an_temporalTranslate
    change (J x * A (x,i) * (J xi)⁻¹) *
        ((J xi * A (xi,j) * (J (xi + Pi.single j 1))⁻¹) *
        ((J xj * A (xj,i) * (J (xj + Pi.single i 1))⁻¹)⁻¹ *
        (J x * A (x,j) * (J xj)⁻¹)⁻¹)) = _
    rw [hc]
    group
  unfold arSpatialDefect aDefect
  change 1 - ((an_temporalTranslate J A (x,i) * (an_temporalTranslate J A (xi,j) *
    ((an_temporalTranslate J A (xj,i))⁻¹ * (an_temporalTranslate J A (x,j))⁻¹))).val.val.trace).re /
    ((g.n+1 : ℕ) : ℝ) = _
  rw [hp, an_public_trace_conjugate]

theorem an_sliceEnergy_temporalTranslate {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (J : ASpatial L → g.image) (A : an_WilsonSlice g L) :
    arSliceEnergy (an_temporalTranslate J A) = arSliceEnergy A := by
  simp [arSliceEnergy, an_spatialDefect_temporalTranslate]

theorem an_publicWilsonKernel_gauge_left {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (J : ASpatial L → g.image) (A B : an_WilsonSlice g L) :
    arKernel β haar (an_temporalTranslate J A) B = arKernel β haar A B := by
  let μ : Measure (ASpatial L → g.image) := Measure.pi fun _ => haar
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulLeftInvariant := Measure.pi.isMulLeftInvariant (fun _ : ASpatial L => haar)
  change (∫ H, arWeight β (an_temporalTranslate J A) B H ∂μ) =
    ∫ H, arWeight β A B H ∂μ
  calc
    _ = ∫ H, arWeight β A B (J⁻¹ * H) ∂μ := by
      apply integral_congr_ae
      filter_upwards with H
      simp only [an_balancedRibbonWeight_dot, an_sliceEnergy_temporalTranslate]
      have h := an_sliceDot_temporal_invariant J⁻¹ (an_temporalTranslate J A) (an_temporalTranslate H B)
      simpa only [an_temporalTranslate_mul, inv_mul_cancel, an_temporalTranslate_one] using
        congrArg (fun t => Real.exp (-β * arSliceEnergy A / 2) * Real.exp (-β * arSliceEnergy B / 2) *
          Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ)) *
          Real.exp ((β / ((g.n+1 : ℕ) : ℝ)) * t)) h.symm
    _ = _ := integral_mul_left_eq_self (μ := μ) (arWeight β A B) J⁻¹

theorem an_publicWilsonKernel_gauge_right {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulRightInvariant] (J : ASpatial L → g.image) (A B : an_WilsonSlice g L) :
    arKernel β haar A (an_temporalTranslate J B) = arKernel β haar A B := by
  let μ : Measure (ASpatial L → g.image) := Measure.pi fun _ => haar
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulRightInvariant := Measure.pi.isMulRightInvariant (fun _ : ASpatial L => haar)
  change (∫ H, arWeight β A (an_temporalTranslate J B) H ∂μ) =
    ∫ H, arWeight β A B H ∂μ
  calc
    _ = ∫ H, arWeight β A B (H * J) ∂μ := by
      apply integral_congr_ae
      filter_upwards with H
      simp only [an_balancedRibbonWeight_dot, an_sliceEnergy_temporalTranslate, an_temporalTranslate_mul]
    _ = _ := integral_mul_right_eq_self (μ := μ) (arWeight β A B) J

theorem an_wilsonTransferOp_eigen_invariant_rep {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (r : ℝ) (hr : r ≠ 0) (f : an_WilsonHilbert g L haar)
    (hf : an_wilsonTransferOp β hβ haar f = r • f) :
    ∃ F : an_WilsonSlice g L → ℝ, (fun A => f A) =ᵐ[an_wilsonSpatialHaar haar] F ∧
      ∀ J A, F (an_temporalTranslate J A) = F A := by
  refine ⟨fun A => r⁻¹ * ∫ B, arKernel β haar A B * f B ∂(an_wilsonSpatialHaar haar), ?_, ?_⟩
  · have hh := an_wilsonTransferOp_rep β hβ haar f
    rw [hf] at hh
    filter_upwards [hh, Lp.coeFn_smul r f] with A ha hb
    change (r • f) A = _ at ha
    change (r • f) A = r * f A at hb
    rw [← ha, hb, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  · intro J A
    simp_rw [an_publicWilsonKernel_gauge_left β haar J A]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_publicWilsonKernel_gauge_left
#print axioms YangMills.PurityGap.an_publicWilsonKernel_gauge_right
#print axioms YangMills.PurityGap.an_wilsonTransferOp_eigen_invariant_rep



noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

theorem an_measurePreserving_wilsonGauge (J : ASpatial L → g.image) :
    MeasurePreserving (an_temporalTranslate J)
      (an_wilsonSpatialHaar haar) (an_wilsonSpatialHaar haar) := by
  classical
  let ψ (i : ASpatial L × Fin 3) (a : g.image) :=
    J i.1 * a * (J (i.1 + Pi.single i.2 1))⁻¹
  have hp (i : ASpatial L × Fin 3) : MeasurePreserving (ψ i) haar haar :=
    (measurePreserving_mul_right haar (J (i.1 + Pi.single i.2 1))⁻¹).comp
      (measurePreserving_mul_left haar (J i.1))
  have hm : Measurable (an_temporalTranslate (g := g) J) :=
    measurable_pi_lambda _ fun i => (hp i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  unfold an_wilsonSpatialHaar
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have he : an_temporalTranslate J ⁻¹' (univ.pi S) = univ.pi (fun i => ψ i ⁻¹' S i) := by
    ext A
    simp [an_temporalTranslate, ψ]
  rw [he, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (hp i).measure_preimage (hS i).nullMeasurableSet

def an_wilsonGaugePullback (J : ASpatial L → g.image) :
    an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar :=
  (Lp.compMeasurePreservingₗᵢ ℝ (an_temporalTranslate J)
    (an_measurePreserving_wilsonGauge haar J)).toContinuousLinearMap

def an_wilsonGaussSubspace : Submodule ℝ (an_WilsonHilbert g L haar) :=
  ⨅ J : ASpatial L → g.image,
    LinearMap.ker (an_wilsonGaugePullback haar J - ContinuousLinearMap.id ℝ _).toLinearMap

theorem an_mem_wilsonGaussSubspace_iff (f : an_WilsonHilbert g L haar) :
    f ∈ an_wilsonGaussSubspace haar ↔ ∀ J : ASpatial L → g.image, an_wilsonGaugePullback haar J f = f := by
  classical
  simp [an_wilsonGaussSubspace, LinearMap.mem_ker, sub_eq_zero]

theorem an_isClosed_wilsonGaussSubspace :
    IsClosed (an_wilsonGaussSubspace (L := L) haar : Set (an_WilsonHilbert g L haar)) := by
  unfold an_wilsonGaussSubspace
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun J =>
    (an_wilsonGaugePullback haar J - ContinuousLinearMap.id ℝ _).isClosed_ker

variable (β : ℝ) (hβ : 0 ≤ β)

theorem an_wilsonTransferOp_mem_Gauss (f : an_WilsonHilbert g L haar) :
    an_wilsonTransferOp β hβ haar f ∈ an_wilsonGaussSubspace haar := by
  rw [an_mem_wilsonGaussSubspace_iff]
  intro J
  apply Lp.ext
  let Tf := an_wilsonTransferOp β hβ haar f
  let R : an_WilsonSlice g L → ℝ :=
    fun A => ∫ B, arKernel β haar A B * f B ∂(an_wilsonSpatialHaar haar)
  have he : (fun A => Tf A) =ᵐ[an_wilsonSpatialHaar haar] R := an_wilsonTransferOp_rep β hβ haar f
  have hc := (an_measurePreserving_wilsonGauge haar J).quasiMeasurePreserving.ae_eq_comp he
  have hp := Lp.coeFn_compMeasurePreserving Tf (an_measurePreserving_wilsonGauge haar J)
  filter_upwards [hp, hc, he] with A hA hB hC
  change _ = (Tf : an_WilsonSlice g L → ℝ) A
  change an_wilsonGaugePullback haar J Tf A = Tf (an_temporalTranslate J A) at hA
  change Tf (an_temporalTranslate J A) = R (an_temporalTranslate J A) at hB
  rw [hA, hB, hC]
  simp_rw [R, an_publicWilsonKernel_gauge_left β haar J A]

def an_wilsonPhysicalTransfer :
    (an_wilsonGaussSubspace (L := L) haar) →L[ℝ] an_wilsonGaussSubspace (L := L) haar :=
  (an_wilsonTransferOp β hβ haar).restrict fun f _ => an_wilsonTransferOp_mem_Gauss haar β hβ f

theorem an_wilsonEigen_mem_Gauss (r : ℝ) (hr : r ≠ 0) (f : an_WilsonHilbert g L haar)
    (hf : an_wilsonTransferOp β hβ haar f = r • f) :
    f ∈ an_wilsonGaussSubspace haar := by
  have hg := (an_wilsonGaussSubspace haar).smul_mem r⁻¹ (an_wilsonTransferOp_mem_Gauss haar β hβ f)
  rw [hf, smul_smul, inv_mul_cancel₀ hr, one_smul] at hg
  exact hg

def an_wilsonPhysicalEigenEquiv (r : ℝ) (hr : r ≠ 0) :
    Module.End.eigenspace (an_wilsonTransferOp (L := L) β hβ haar).toLinearMap r ≃ₗ[ℝ]
      Module.End.eigenspace (an_wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r where
  toFun x := ⟨⟨x.val, an_wilsonEigen_mem_Gauss haar β hβ r hr x.val
    (Module.End.mem_eigenspace_iff.mp x.property)⟩, by
      apply Module.End.mem_eigenspace_iff.mpr
      apply Subtype.ext
      exact Module.End.mem_eigenspace_iff.mp x.property⟩
  invFun x := ⟨x.val.val, by
    apply Module.End.mem_eigenspace_iff.mpr
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp x.property)⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)
  map_add' x y := Subtype.ext (Subtype.ext rfl)
  map_smul' c x := Subtype.ext (Subtype.ext rfl)

theorem an_wilsonPhysicalEigen_finrank (r : ℝ) (hr : r ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (an_wilsonTransferOp (L := L) β hβ haar).toLinearMap r) =
      Module.finrank ℝ (Module.End.eigenspace (an_wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r) :=
  (an_wilsonPhysicalEigenEquiv (L := L) haar β hβ r hr).finrank_eq

theorem an_wilsonPhysicalTransfer_compact :
    IsCompactOperator (an_wilsonPhysicalTransfer (L := L) haar β hβ) :=
  (an_wilsonTransferOp_compact (L := L) β haar hβ).restrict
    (fun f _ => an_wilsonTransferOp_mem_Gauss haar β hβ f)
    (an_isClosed_wilsonGaussSubspace haar)

theorem an_wilsonPhysicalTransfer_symmetric :
    (an_wilsonPhysicalTransfer (L := L) haar β hβ).IsSymmetric :=
  fun x y => an_wilsonTransferOp_symmetric β haar hβ x.val y.val

theorem an_wilsonPhysicalTransfer_pos (x : an_wilsonGaussSubspace (L := L) haar) :
    0 ≤ inner ℝ x (an_wilsonPhysicalTransfer haar β hβ x) :=
  an_wilsonTransferOp_pos β haar hβ x.val

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_isClosed_wilsonGaussSubspace
#print axioms YangMills.PurityGap.an_wilsonTransferOp_mem_Gauss
#print axioms YangMills.PurityGap.an_wilsonEigen_mem_Gauss
#print axioms YangMills.PurityGap.an_wilsonPhysicalEigenEquiv
#print axioms YangMills.PurityGap.an_wilsonPhysicalEigen_finrank

#print axioms YangMills.PurityGap.an_wilsonPhysicalTransfer_compact
#print axioms YangMills.PurityGap.an_wilsonPhysicalTransfer_symmetric
#print axioms YangMills.PurityGap.an_wilsonPhysicalTransfer_pos




noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

local instance an_wilsonGaussSubspace_complete : CompleteSpace (an_wilsonGaussSubspace (L := L) haar) :=
  (an_isClosed_wilsonGaussSubspace (L := L) haar).isComplete.completeSpace_coe

def an_wilsonPhysicalData : PositiveSpectralData (an_wilsonPhysicalTransfer (L := L) haar β hβ) :=
  compactSpectralData _ (an_wilsonPhysicalTransfer_compact haar β hβ)
    (an_wilsonPhysicalTransfer_symmetric haar β hβ) (an_wilsonPhysicalTransfer_pos haar β hβ)

theorem an_wilsonAmbientTrace_eq_physical (M : ℕ) (hM : 0 < M) :
    (∑' k, (ENNReal.ofReal ((an_wilsonTransferData (L := L) β hβ haar).value k))^M) =
      ∑' k, (ENNReal.ofReal ((an_wilsonPhysicalData (L := L) haar β hβ).value k))^M := by
  let D := an_wilsonTransferData (L := L) β hβ haar
  let E := an_wilsonPhysicalData (L := L) haar β hβ
  apply spectralPowerSumOfCounts D.value E.value M hM
  · intro r hr
    letI : Finite {i : (Σ j, D.J j) | i.1 = r} :=
      finite_coe_iff.mpr ((D.finiteAbove r hr).subset (fun _ h => le_of_eq h.symm))
    exact finite_coe_iff.mp
      (Finite.of_injective _ (selectedPositiveFiberEquiv (fun i : Σ j, D.J j => i.1) D.finiteAbove hr).injective)
  · intro r hr
    letI : Finite {i : (Σ j, E.J j) | i.1 = r} :=
      finite_coe_iff.mpr ((E.finiteAbove r hr).subset (fun _ h => le_of_eq h.symm))
    exact finite_coe_iff.mp
      (Finite.of_injective _ (selectedPositiveFiberEquiv (fun i : Σ j, E.J j => i.1) E.finiteAbove hr).injective)
  · intro r hr
    calc
      _ = Module.finrank ℝ (Module.End.eigenspace (an_wilsonTransferOp (L := L) β hβ haar).toLinearMap r) :=
        selectedPositiveMultiplicity _ (an_wilsonTransferOp_symmetric β haar hβ)
          D.B (fun i => i.1) D.eigen D.finiteAbove hr
      _ = Module.finrank ℝ (Module.End.eigenspace (an_wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r) :=
        an_wilsonPhysicalEigen_finrank haar β hβ r hr.ne'
      _ = _ := (selectedPositiveMultiplicity _ (an_wilsonPhysicalTransfer_symmetric haar β hβ)
        E.B (fun i => i.1) E.eigen E.finiteAbove hr).symm

theorem an_rectangularWilsonPartition_physicalSpectralTrace (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    ENNReal.ofReal (arPartition g L M β haar) =
      ∑' k, (ENNReal.ofReal ((an_wilsonPhysicalData (L := L) haar β hβ).value k))^M :=
  (an_rectangularWilsonPartition_spectralTrace β hβ haar hM).trans
    (an_wilsonAmbientTrace_eq_physical haar β hβ M (by omega))

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonAmbientTrace_eq_physical
#print axioms YangMills.PurityGap.an_rectangularWilsonPartition_physicalSpectralTrace



noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace YangMills.PurityGap

theorem an_rectangularWilsonPartition_pos (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ) [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    0 < arPartition g L M β haar := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ARectSite L M × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (ARectLinks g.image L M) := Pi.opensMeasurableSpace
  have hc : Continuous (arEnergy (g := g) (L := L) (M := M)) := by
    unfold arEnergy
    apply continuous_finsetSum _
    intro p _
    change Continuous (fun U : ARectLinks g.image L M =>
      aDefect g (arPlaquette U p.1 p.2.val.1 p.2.val.2))
    apply (arContinuous_defect g).comp
    unfold arPlaquette
    fun_prop
  let μ : Measure (ARectLinks g.image L M) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ARectSite L M × Fin 4 => haar))
  letI : NeZero μ := ⟨fun h => by
    have hu := measure_univ (μ := μ)
    rw [h] at hu
    simp at hu⟩
  change 0 < ∫ U, Real.exp (-β * arEnergy U) ∂μ
  apply integral_exp_pos
  exact (Real.continuous_exp.comp (hc.const_mul (-β))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem an_paddedEigenvalue_nonnegative {I : Type*} (e : I → ℝ)
    (hf : ∀ t > 0, {i | t ≤ e i}.Finite) (n : ℕ) : 0 ≤ paddedEigenvalue e hf n := by
  unfold paddedEigenvalue
  cases h : nextPositive e hf (selectedThrough e hf n) with
  | none => exact le_rfl
  | some i => exact (nextPositive_some e hf h).2.1.le

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def an_physicalLambda (n : ℕ) : ℝ := (an_wilsonPhysicalData (L := L) haar β hβ).value n

theorem an_physicalLambda_nonneg (n : ℕ) : 0 ≤ an_physicalLambda (L := L) haar β hβ n :=
  an_paddedEigenvalue_nonnegative _ _ n

theorem an_physicalLambda_antitone : Antitone (an_physicalLambda (L := L) haar β hβ) :=
  paddedEigenvalue_antitone _ _

theorem an_realPhysicalPowerSum (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    Summable (fun n => (an_physicalLambda (L := L) haar β hβ n)^M) ∧
      (∑' n, (an_physicalLambda (L := L) haar β hβ n)^M) =
        arPartition g L M β haar := by
  let f : ℕ → ℝ≥0∞ := fun n => (ENNReal.ofReal (an_physicalLambda (L := L) haar β hβ n))^M
  have ht : (∑' n, f n) = ENNReal.ofReal (arPartition g L M β haar) :=
    (an_rectangularWilsonPartition_physicalSpectralTrace haar β hβ M hM).symm
  have hf (n : ℕ) : (f n).toReal = (an_physicalLambda (L := L) haar β hβ n)^M := by
    rw [show f n = _ from rfl, ENNReal.toReal_pow, ENNReal.toReal_ofReal (an_physicalLambda_nonneg haar β hβ n)]
  have hfin : (∑' n, f n) ≠ ⊤ := by rw [ht]; exact ENNReal.ofReal_ne_top
  constructor
  · simpa only [hf] using ENNReal.summable_toReal hfin
  · simp_rw [← hf]
    rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hfin (ENNReal.le_tsum n)), ht]
    exact ENNReal.toReal_ofReal (an_rectangularWilsonPartition_pos g L M β haar).le

theorem an_physicalLambda_zero_pos : 0 < an_physicalLambda (L := L) haar β hβ 0 := by
  by_contra! h
  have hzero (n : ℕ) : an_physicalLambda (L := L) haar β hβ n = 0 :=
    le_antisymm ((an_physicalLambda_antitone (L := L) haar β hβ (Nat.zero_le n)).trans h)
      (an_physicalLambda_nonneg haar β hβ n)
  have he := (an_realPhysicalPowerSum (L := L) haar β hβ 2 le_rfl).2
  simp_rw [hzero] at he
  simp at he
  linarith [an_rectangularWilsonPartition_pos g L 2 β haar]

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_rectangularWilsonPartition_pos
#print axioms YangMills.PurityGap.an_realPhysicalPowerSum
#print axioms YangMills.PurityGap.an_physicalLambda_zero_pos

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace YangMills.PurityGap

theorem aPartition_physicalSpectralTrace {g : GaugeGroup} (L : Fin 3 → ℕ+) (P : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (β : ℝ) (hβ : 0 ≤ β) (hP : 2 ≤ P.val) :
    ENNReal.ofReal (aPartition g (aExtents L P) β haar) =
      ∑' k, (ENNReal.ofReal (an_physicalLambda (L := L) haar β hβ k))^P.val := by
  rw [aPartition_at_rect]
  exact an_rectangularWilsonPartition_physicalSpectralTrace haar β hβ P.val hP

#print axioms aPartition_physicalSpectralTrace
end YangMills.PurityGap

