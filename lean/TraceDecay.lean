import TraceSpectrumGap

/-! The selected centred-trace correlator is a Laplace transform. For the
same actor the gap bounds each logarithmic slope of this correlator. -/
noncomputable section
namespace YangMills.PurityGap.ProbeGap
open MeasureTheory Set Filter YM YM.Spec YM.EveryPhase YM.TraceExtension
open YM.OS.Semigroup YangMills.PurityGap.Packet6 YangMills.PurityGap.Rows
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem transform_nonzero {μ : Measure E4} (h : μ ≠ 0) (t : ℝ) :
    transform timeAxis t μ ≠ 0 := by
  intro he
  have hh : μ {p | (↑(descent timeAxis t p):ℝ≥0∞) ≠ 0} = 0 := by
    have hu := (withDensity_apply_eq_zero (s := univ) (μ := μ)
      (measurable_coe_nnreal_ennreal.comp (YM.OS.Semigroup.measurable timeAxis t))).mp
      (show transform timeAxis t μ univ = 0 by rw [he]; rfl)
    simpa only [Function.comp_apply, inter_univ] using hu
  have ha : {p | (↑(descent timeAxis t p):ℝ≥0∞) ≠ 0} = univ := by
    apply eq_univ_of_forall
    intro p
    have hc : 0 < descent timeAxis t p := Real.exp_pos _
    exact (ENNReal.coe_pos.mpr hc).ne'
  rw [ha] at hh
  exact h (Measure.measure_univ_eq_zero.mp hh)

theorem contract {μ : Measure E4} {Δ t : ℝ} (hμ : μ (lowBand Δ) = 0)
    (ht : 0 ≤ t) [IsFiniteMeasure μ] :
    (transform timeAxis t μ).real univ ≤ Real.exp (-t*Δ) * μ.real univ := by
  let b : ℝ≥0 := ⟨Real.exp (-t*Δ), (Real.exp_pos _).le⟩
  have he : transform timeAxis t μ univ ≤ (b:ℝ≥0∞) * μ univ := by
    rw [transform, withDensity_apply _ MeasurableSet.univ, ← setLIntegral_const]
    apply lintegral_mono_ae
    rw [Measure.restrict_univ]
    filter_upwards [(show ∀ᵐ p ∂μ, p ∉ lowBand Δ from ae_iff.mpr (by simpa using hμ))]
      with p hp
    apply ENNReal.coe_le_coe.mpr
    change Real.exp (-t*p timeAxis) ≤ Real.exp (-t*Δ)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_of_not_gt (show ¬ p timeAxis < Δ from hp)) (neg_nonpos.mpr ht))
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (measure_ne_top μ univ)) he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hl
  exact hl

variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book}
  {f : Extraction.Order} (F : Final C f S) (L : Almanac F)

theorem positive (h : Visible C F) (s : ℝ) (hs : 0 < s) : 0 < (euclidean F s).re := by
  obtain ⟨μ,hm,_⟩ := traceSpectrum_exists F
  haveI := hm.damped_mass s hs
  rw [hm.laplace s hs,Complex.ofReal_re]
  exact ENNReal.toReal_pos
    (mt Measure.measure_univ_eq_zero.mp (transform_nonzero (nonzero_measure C F h hm) s))
    (measure_ne_top _ _)

theorem decay {Δ : ℝ} (h : Gap C L Δ) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (euclidean F (s+t)).re ≤ Real.exp (-t*Δ) * (euclidean F s).re := by
  obtain ⟨μ,hm,_⟩ := traceSpectrum_exists F
  haveI := hm.damped_mass s hs
  have hμ : transform timeAxis s μ (lowBand Δ) = 0 :=
    withDensity_absolutelyContinuous μ _ (low_null C F L h hm)
  rw [hm.laplace (s+t) (by linarith),hm.laplace s hs,Complex.ofReal_re,Complex.ofReal_re,
      ← growth]
  exact contract hμ ht

theorem slope {Δ : ℝ} (h : Gap C L Δ) (hv : Visible C F)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Δ ≤ (Real.log (euclidean F s).re - Real.log (euclidean F (s+t)).re)/t := by
  have he := Real.log_le_log (positive C F hv (s+t) (by linarith)) (decay C F L h hs ht.le)
  rw [Real.log_mul (Real.exp_pos _).ne' (positive C F hv s hs).ne',Real.log_exp] at he
  rw [le_div_iff₀ ht]
  linarith

#print axioms positive
#print axioms decay
#print axioms slope
end YangMills.PurityGap.ProbeGap
