import PurityGapWilsonOperatorRepV4

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem spatialDefect_temporalTranslate {g : GaugeGroup} {L : ℕ}
    (J : Spatial L → g.image) (A : WilsonSlice g L)
    (x : Spatial L) (i j : Fin 3) :
    spatialDefect (temporalTranslate J A) x i j = spatialDefect A x i j := by
  let xi := x + Pi.single i 1
  let xj := x + Pi.single j 1
  have hc : xj + Pi.single i 1 = xi + Pi.single j 1 := by
    unfold xi xj
    exact add_right_comm _ _ _
  have hp :
      (temporalTranslate J A (x,i) * (temporalTranslate J A (xi,j) *
        ((temporalTranslate J A (xj,i))⁻¹ * (temporalTranslate J A (x,j))⁻¹))) =
      J x * (A (x,i) * (A (xi,j) * ((A (xj,i))⁻¹ * (A (x,j))⁻¹))) * (J x)⁻¹ := by
    unfold temporalTranslate
    change (J x * A (x,i) * (J xi)⁻¹) *
        ((J xi * A (xi,j) * (J (xi + Pi.single j 1))⁻¹) *
        ((J xj * A (xj,i) * (J (xj + Pi.single i 1))⁻¹)⁻¹ *
        (J x * A (x,j) * (J xj)⁻¹)⁻¹)) = _
    rw [hc]
    group
  unfold spatialDefect pubDefect
  change 1 - ((temporalTranslate J A (x,i) * (temporalTranslate J A (xi,j) *
    ((temporalTranslate J A (xj,i))⁻¹ * (temporalTranslate J A (x,j))⁻¹))).val.val.trace).re /
    ((g.n+1 : ℕ) : ℝ) = _
  rw [hp, public_trace_conjugate]

theorem sliceEnergy_temporalTranslate {g : GaugeGroup} {L : ℕ} [NeZero L]
    (J : Spatial L → g.image) (A : WilsonSlice g L) :
    sliceEnergy (temporalTranslate J A) = sliceEnergy A := by
  simp [sliceEnergy, spatialDefect_temporalTranslate]

theorem publicWilsonKernel_gauge_left {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (J : Spatial L → g.image) (A B : WilsonSlice g L) :
    publicWilsonKernel β haar (temporalTranslate J A) B = publicWilsonKernel β haar A B := by
  let μ : Measure (Spatial L → g.image) := Measure.pi fun _ => haar
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulLeftInvariant := Measure.pi.isMulLeftInvariant (fun _ : Spatial L => haar)
  change (∫ H, balancedRibbonWeight β (temporalTranslate J A) B H ∂μ) =
    ∫ H, balancedRibbonWeight β A B H ∂μ
  calc
    _ = ∫ H, balancedRibbonWeight β A B (J⁻¹ * H) ∂μ := by
      apply integral_congr_ae
      filter_upwards with H
      simp only [balancedRibbonWeight_dot, sliceEnergy_temporalTranslate]
      have h := sliceDot_temporal_invariant J⁻¹ (temporalTranslate J A) (temporalTranslate H B)
      simpa only [temporalTranslate_mul, inv_mul_cancel, temporalTranslate_one] using
        congrArg (fun t => Real.exp (-β * sliceEnergy A / 2) * Real.exp (-β * sliceEnergy B / 2) *
          Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ)) *
          Real.exp ((β / ((g.n+1 : ℕ) : ℝ)) * t)) h.symm
    _ = _ := integral_mul_left_eq_self (μ := μ) (balancedRibbonWeight β A B) J⁻¹

theorem publicWilsonKernel_gauge_right {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulRightInvariant] (J : Spatial L → g.image) (A B : WilsonSlice g L) :
    publicWilsonKernel β haar A (temporalTranslate J B) = publicWilsonKernel β haar A B := by
  let μ : Measure (Spatial L → g.image) := Measure.pi fun _ => haar
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulRightInvariant := Measure.pi.isMulRightInvariant (fun _ : Spatial L => haar)
  change (∫ H, balancedRibbonWeight β A (temporalTranslate J B) H ∂μ) =
    ∫ H, balancedRibbonWeight β A B H ∂μ
  calc
    _ = ∫ H, balancedRibbonWeight β A B (H * J) ∂μ := by
      apply integral_congr_ae
      filter_upwards with H
      simp only [balancedRibbonWeight_dot, sliceEnergy_temporalTranslate, temporalTranslate_mul]
    _ = _ := integral_mul_right_eq_self (μ := μ) (balancedRibbonWeight β A B) J

theorem wilsonTransferOp_eigen_invariant_rep {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (r : ℝ) (hr : r ≠ 0) (f : WilsonHilbert g L haar)
    (hf : wilsonTransferOp β hβ haar f = r • f) :
    ∃ F : WilsonSlice g L → ℝ, (fun A => f A) =ᵐ[wilsonSpatialHaar haar] F ∧
      ∀ J A, F (temporalTranslate J A) = F A := by
  refine ⟨fun A => r⁻¹ * ∫ B, publicWilsonKernel β haar A B * f B ∂(wilsonSpatialHaar haar), ?_, ?_⟩
  · have hh := wilsonTransferOp_rep β hβ haar f
    rw [hf] at hh
    filter_upwards [hh, Lp.coeFn_smul r f] with A ha hb
    change (r • f) A = _ at ha
    change (r • f) A = r * f A at hb
    rw [← ha, hb, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  · intro J A
    simp_rw [publicWilsonKernel_gauge_left β haar J A]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.publicWilsonKernel_gauge_left
#print axioms YangMills.PurityGap.publicWilsonKernel_gauge_right
#print axioms YangMills.PurityGap.wilsonTransferOp_eigen_invariant_rep
