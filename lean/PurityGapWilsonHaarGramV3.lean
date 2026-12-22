import PurityGapWilsonDotV5

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem temporalTranslate_mul {g : GaugeGroup} {L : ℕ}
    (J H : Spatial L → g.image) (A : Spatial L × Fin 3 → g.image) :
    temporalTranslate J (temporalTranslate H A) = temporalTranslate (J * H) A := by
  funext e
  unfold temporalTranslate
  simp only [Pi.mul_apply, mul_inv_rev, mul_assoc]

theorem temporalTranslate_one {g : GaugeGroup} {L : ℕ}
    (A : Spatial L × Fin 3 → g.image) :
    temporalTranslate (1 : Spatial L → g.image) A = A := by
  funext e
  simp [temporalTranslate]

def avgTensorSlice {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) (d : ℕ) (A : Spatial L × Fin 3 → g.image)
    (w : Fin d → SliceCoords g L) : ℝ :=
  ∫ H : Spatial L → g.image, tensorSlice d (temporalTranslate H A) w
    ∂(Measure.pi fun _ => haar)

theorem continuous_gaugeCoord (g : GaugeGroup) (k : GaugeCoord g) :
    Continuous (fun A : g.image => gaugeCoord g A k) := by
  have hm : Continuous (fun A : g.image => (A.val.val : Matrix _ _ ℂ)) :=
    (continuous_subtype_val : Continuous (fun U : UnitaryRepresentation g.n => U.val)).comp
      (continuous_subtype_val : Continuous (fun A : g.image => A.val))
  have he := hm.matrix_elem k.1.1 k.1.2
  unfold gaugeCoord
  split
  · exact Complex.continuous_im.comp he
  · exact Complex.continuous_re.comp he

theorem continuous_temporal_tensor {g : GaugeGroup} {L : ℕ} (d : ℕ)
    (A : Spatial L × Fin 3 → g.image) (w : Fin d → SliceCoords g L) :
    Continuous (fun H : Spatial L → g.image => tensorSlice d (temporalTranslate H A) w) := by
  unfold tensorSlice
  apply continuous_finsetProd _
  intro i _
  apply (continuous_gaugeCoord g ((w i).2)).comp
  unfold temporalTranslate
  fun_prop

theorem Haar_slice_power_gram {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (A B : Spatial L × Fin 3 → g.image) (d : ℕ) :
    (∫ H : Spatial L → g.image, (sliceDot A (temporalTranslate H B))^d
      ∂(Measure.pi fun _ => haar)) =
      ∑ w : Fin d → SliceCoords g L, avgTensorSlice haar d A w * avgTensorSlice haar d B w := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  let μ : Measure (Spatial L → g.image) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L => haar))
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulLeftInvariant := Measure.pi.isMulLeftInvariant (fun _ : Spatial L => haar)
  have hleft (J : Spatial L → g.image) :
      (∫ H, (sliceDot (temporalTranslate J A) (temporalTranslate H B))^d ∂μ) =
      ∫ H, (sliceDot A (temporalTranslate H B))^d ∂μ := by
    calc
      _ = ∫ H, (sliceDot A (temporalTranslate (J⁻¹ * H) B))^d ∂μ := by
        apply integral_congr_ae
        filter_upwards with H
        congr 1
        rw [← sliceDot_temporal_invariant J⁻¹, temporalTranslate_mul, temporalTranslate_mul]
        simp [temporalTranslate_one]
      _ = _ := integral_mul_left_eq_self (μ := μ)
        (fun H => (sliceDot A (temporalTranslate H B))^d) J⁻¹
  have hint (C : Spatial L × Fin 3 → g.image) (w : Fin d → SliceCoords g L) :
      Integrable (fun H => tensorSlice d (temporalTranslate H C) w) μ :=
    (continuous_temporal_tensor d C w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ H, (sliceDot A (temporalTranslate H B))^d ∂μ) = _
  calc
    _ = ∫ J, (∫ H, (sliceDot (temporalTranslate J A) (temporalTranslate H B))^d ∂μ) ∂μ := by
      simp_rw [hleft, integral_const, probReal_univ, one_smul]
    _ = ∫ J, ∑ w : Fin d → SliceCoords g L,
          tensorSlice d (temporalTranslate J A) w * avgTensorSlice haar d B w ∂μ := by
      apply integral_congr_ae
      filter_upwards with J
      simp_rw [sliceDot_power]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, avgTensorSlice, μ]
      · intro w _
        exact (hint B w).const_mul _
    _ = _ := by
      rw [integral_finsetSum]
      · simp_rw [integral_mul_const, avgTensorSlice, μ]
      · intro w _
        exact (hint A w).mul_const _

end YangMills.PurityGap
#print axioms YangMills.PurityGap.Haar_slice_power_gram
