import PurityGapWilsonAnisotropicReplay
import KernelL2Norm
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import CompactTraceConvergence
import CycleLimit
import GramGeneralTrace
import SpectralMultiplicityCount

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix Topology
namespace YangMills.PurityGap

abbrev an_GaugeEntry (g : GaugeGroup) := Fin (g.n+1) × Fin (g.n+1)
abbrev an_GaugeCoord (g : GaugeGroup) := an_GaugeEntry g × Bool

def an_gaugeCoord (g : GaugeGroup) (A : g.image) (k : an_GaugeCoord g) : ℝ :=
  if k.2 then (A.val.val k.1.1 k.1.2).im else (A.val.val k.1.1 k.1.2).re

theorem an_public_trace_dot (g : GaugeGroup) (A B : g.image) :
    (A * B⁻¹).val.val.trace.re =
      ∑ k : an_GaugeCoord g, an_gaugeCoord g A k * an_gaugeCoord g B k := by
  classical
  change ((A.val.val : Matrix _ _ ℂ) * (B.val.val)ᴴ).trace.re = _
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [an_gaugeCoord, add_comm]

abbrev an_SliceCoords (g : GaugeGroup) (L : Fin 3 → ℕ+) := (ASpatial L × Fin 3) × an_GaugeCoord g

def an_sliceDot {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A B : ASpatial L × Fin 3 → g.image) : ℝ :=
  ∑ k : an_SliceCoords g L, an_gaugeCoord g (A k.1) k.2 * an_gaugeCoord g (B k.1) k.2

def an_temporalTranslate {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (H : ASpatial L → g.image) (B : ASpatial L × Fin 3 → g.image) :
    ASpatial L × Fin 3 → g.image :=
  fun xi => H xi.1 * B xi * (H (xi.1 + Pi.single xi.2 1))⁻¹

theorem an_ribbonEnergy_dot {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A B : ASpatial L × Fin 3 → g.image) (H : ASpatial L → g.image) :
    arRibbonEnergy A B H = (Fintype.card (ASpatial L × Fin 3) : ℝ) -
      an_sliceDot A (an_temporalTranslate H B) / ((g.n+1 : ℕ) : ℝ) := by
  classical
  unfold arRibbonEnergy
  change (∑ x, ∑ i : Fin 3, aDefect g (A (x,i) * (an_temporalTranslate H B (x,i))⁻¹)) = _
  rw [← Fintype.sum_prod_type (fun xi : ASpatial L × Fin 3 =>
    aDefect g (A xi * (an_temporalTranslate H B xi)⁻¹))]
  simp only [aDefect, an_public_trace_dot, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  unfold an_sliceDot
  simp only [Fintype.sum_prod_type, Finset.card_univ, div_eq_mul_inv, ← Finset.sum_mul]

theorem an_balancedRibbonWeight_dot {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (A B : ASpatial L × Fin 3 → g.image) (H : ASpatial L → g.image) :
    arWeight β A B H =
      Real.exp (-β * arSliceEnergy A / 2) * Real.exp (-β * arSliceEnergy B / 2) *
      Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ)) *
      Real.exp ((β / ((g.n+1 : ℕ) : ℝ)) * an_sliceDot A (an_temporalTranslate H B)) := by
  unfold arWeight
  rw [an_ribbonEnergy_dot, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

def an_tensorSlice {g : GaugeGroup} {L : Fin 3 → ℕ+} (d : ℕ)
    (A : ASpatial L × Fin 3 → g.image) (w : Fin d → an_SliceCoords g L) : ℝ :=
  ∏ i, an_gaugeCoord g (A (w i).1) (w i).2

theorem an_sliceDot_power {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A B : ASpatial L × Fin 3 → g.image) (d : ℕ) :
    an_sliceDot A B ^ d =
      ∑ w : Fin d → an_SliceCoords g L, an_tensorSlice d A w * an_tensorSlice d B w := by
  classical
  conv_lhs => rw [← Fin.prod_const]
  unfold an_sliceDot an_tensorSlice
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

def an_taylorWeight (β : ℝ) (n d : ℕ) : ℝ :=
  (β / ((n+1 : ℕ) : ℝ)) ^ d / d.factorial

theorem an_taylorWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (n d : ℕ) :
    0 ≤ an_taylorWeight β n d := by
  unfold an_taylorWeight
  positivity

theorem an_finiteTaylorSlice_gram {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ) (N : ℕ)
    (A B : ASpatial L × Fin 3 → g.image) :
    (∑ d ∈ Finset.range N, ((β / ((g.n+1 : ℕ) : ℝ)) * an_sliceDot A B)^d / d.factorial) =
      ∑ d ∈ Finset.range N, an_taylorWeight β g.n d *
        ∑ w : Fin d → an_SliceCoords g L, an_tensorSlice d A w * an_tensorSlice d B w := by
  classical
  apply Finset.sum_congr rfl
  intro d _
  rw [← an_sliceDot_power]
  unfold an_taylorWeight
  rw [mul_pow]
  ring

theorem an_real_exp_range_error (B x : ℝ) (N : ℕ)
    (hB : |x| ≤ B) (hN : B / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    |Real.exp x - ∑ d ∈ Finset.range N, x^d / d.factorial| ≤ B^N / N.factorial * 2 := by
  have hx : ‖(x : ℂ)‖ / (N.succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right hB (by positivity)).trans hN
  have h := Complex.exp_bound' hx
  have hr : |Real.exp x - ∑ d ∈ Finset.range N, x^d / d.factorial| ≤ |x|^N / N.factorial * 2 := by
    simpa only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using h
  exact hr.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hB _) (by positivity))
    (by norm_num))

theorem an_public_trace_conjugate (g : GaugeGroup) (H X : g.image) :
    (H * X * H⁻¹).val.val.trace.re = X.val.val.trace.re := by
  change (((H.val.val : Matrix _ _ ℂ) * X.val.val) * (H⁻¹).val.val).trace.re = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  have h : ((H⁻¹).val.val : Matrix _ _ ℂ) * H.val.val = 1 := by
    change (H⁻¹ * H).val.val = 1
    rw [inv_mul_cancel]
    rfl
  rw [h, one_mul]

theorem an_sliceDot_temporal_invariant {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (H : ASpatial L → g.image) (A B : ASpatial L × Fin 3 → g.image) :
    an_sliceDot (an_temporalTranslate H A) (an_temporalTranslate H B) = an_sliceDot A B := by
  classical
  have expand (A' B' : ASpatial L × Fin 3 → g.image) :
      an_sliceDot A' B' = ∑ e : ASpatial L × Fin 3, (A' e * (B' e)⁻¹).val.val.trace.re := by
    unfold an_sliceDot
    rw [Fintype.sum_prod_type]
    simp_rw [← an_public_trace_dot]
  rw [expand, expand]
  apply Finset.sum_congr rfl
  rintro ⟨x,i⟩ _
  have h : an_temporalTranslate H A (x,i) * (an_temporalTranslate H B (x,i))⁻¹ =
      H x * (A (x,i) * (B (x,i))⁻¹) * (H x)⁻¹ := by
    unfold an_temporalTranslate
    group
  rw [h, an_public_trace_conjugate]

theorem an_taylorTail_tendsto_zero (B : ℝ) :
    Filter.Tendsto (fun N : ℕ => B^N / N.factorial * 2) Filter.atTop (𝓝 0) := by
  simpa only [zero_mul] using (Real.summable_pow_div_factorial B).tendsto_atTop_zero.mul_const (2 : ℝ)

theorem an_gaugeCoord_abs_le_one (g : GaugeGroup) (A : g.image) (k : an_GaugeCoord g) :
    |an_gaugeCoord g A k| ≤ 1 := by
  have hn := entry_norm_bound_of_unitary A.val.property k.1.1 k.1.2
  unfold an_gaugeCoord
  split
  · exact (Complex.abs_im_le_norm _).trans hn
  · exact (Complex.abs_re_le_norm _).trans hn

theorem an_sliceDot_abs_bound {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A B : ASpatial L × Fin 3 → g.image) :
    |an_sliceDot A B| ≤ (Fintype.card (an_SliceCoords g L) : ℝ) := by
  classical
  unfold an_sliceDot
  rw [← Real.norm_eq_abs]
  calc
    ‖∑ k : an_SliceCoords g L, an_gaugeCoord g (A k.1) k.2 * an_gaugeCoord g (B k.1) k.2‖ ≤
        ∑ k : an_SliceCoords g L, ‖an_gaugeCoord g (A k.1) k.2 * an_gaugeCoord g (B k.1) k.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : an_SliceCoords g L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (an_gaugeCoord_abs_le_one _ _ _) (an_gaugeCoord_abs_le_one _ _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = _ := by simp

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_public_trace_dot
#print axioms YangMills.PurityGap.an_ribbonEnergy_dot
#print axioms YangMills.PurityGap.an_balancedRibbonWeight_dot
#print axioms YangMills.PurityGap.an_finiteTaylorSlice_gram
#print axioms YangMills.PurityGap.an_real_exp_range_error

#print axioms YangMills.PurityGap.an_sliceDot_temporal_invariant
#print axioms YangMills.PurityGap.an_taylorTail_tendsto_zero

#print axioms YangMills.PurityGap.an_sliceDot_abs_bound




noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem an_temporalTranslate_mul {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (J H : ASpatial L → g.image) (A : ASpatial L × Fin 3 → g.image) :
    an_temporalTranslate J (an_temporalTranslate H A) = an_temporalTranslate (J * H) A := by
  funext e
  unfold an_temporalTranslate
  simp only [Pi.mul_apply, mul_inv_rev, mul_assoc]

theorem an_temporalTranslate_one {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A : ASpatial L × Fin 3 → g.image) :
    an_temporalTranslate (1 : ASpatial L → g.image) A = A := by
  funext e
  simp [an_temporalTranslate]

def an_avgTensorSlice {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (haar : Measure g.image) (d : ℕ) (A : ASpatial L × Fin 3 → g.image)
    (w : Fin d → an_SliceCoords g L) : ℝ :=
  ∫ H : ASpatial L → g.image, an_tensorSlice d (an_temporalTranslate H A) w
    ∂(Measure.pi fun _ => haar)

theorem an_continuous_gaugeCoord (g : GaugeGroup) (k : an_GaugeCoord g) :
    Continuous (fun A : g.image => an_gaugeCoord g A k) := by
  have hm : Continuous (fun A : g.image => (A.val.val : Matrix _ _ ℂ)) :=
    (continuous_subtype_val : Continuous (fun U : UnitaryRepresentation g.n => U.val)).comp
      (continuous_subtype_val : Continuous (fun A : g.image => A.val))
  have he := hm.matrix_elem k.1.1 k.1.2
  unfold an_gaugeCoord
  split
  · exact Complex.continuous_im.comp he
  · exact Complex.continuous_re.comp he

theorem an_continuous_temporal_tensor {g : GaugeGroup} {L : Fin 3 → ℕ+} (d : ℕ)
    (A : ASpatial L × Fin 3 → g.image) (w : Fin d → an_SliceCoords g L) :
    Continuous (fun H : ASpatial L → g.image => an_tensorSlice d (an_temporalTranslate H A) w) := by
  unfold an_tensorSlice
  apply continuous_finsetProd _
  intro i _
  apply (an_continuous_gaugeCoord g ((w i).2)).comp
  unfold an_temporalTranslate
  fun_prop

theorem an_Haar_slice_power_gram {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (A B : ASpatial L × Fin 3 → g.image) (d : ℕ) :
    (∫ H : ASpatial L → g.image, (an_sliceDot A (an_temporalTranslate H B))^d
      ∂(Measure.pi fun _ => haar)) =
      ∑ w : Fin d → an_SliceCoords g L, an_avgTensorSlice haar d A w * an_avgTensorSlice haar d B w := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (ASpatial L → g.image) := Pi.opensMeasurableSpace
  let μ : Measure (ASpatial L → g.image) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L => haar))
  letI : IsFiniteMeasure haar := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite haar := IsFiniteMeasure.toSigmaFinite haar
  letI : μ.IsMulLeftInvariant := Measure.pi.isMulLeftInvariant (fun _ : ASpatial L => haar)
  have hleft (J : ASpatial L → g.image) :
      (∫ H, (an_sliceDot (an_temporalTranslate J A) (an_temporalTranslate H B))^d ∂μ) =
      ∫ H, (an_sliceDot A (an_temporalTranslate H B))^d ∂μ := by
    calc
      _ = ∫ H, (an_sliceDot A (an_temporalTranslate (J⁻¹ * H) B))^d ∂μ := by
        apply integral_congr_ae
        filter_upwards with H
        congr 1
        rw [← an_sliceDot_temporal_invariant J⁻¹, an_temporalTranslate_mul, an_temporalTranslate_mul]
        simp [an_temporalTranslate_one]
      _ = _ := integral_mul_left_eq_self (μ := μ)
        (fun H => (an_sliceDot A (an_temporalTranslate H B))^d) J⁻¹
  have hint (C : ASpatial L × Fin 3 → g.image) (w : Fin d → an_SliceCoords g L) :
      Integrable (fun H => an_tensorSlice d (an_temporalTranslate H C) w) μ :=
    (an_continuous_temporal_tensor d C w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ H, (an_sliceDot A (an_temporalTranslate H B))^d ∂μ) = _
  calc
    _ = ∫ J, (∫ H, (an_sliceDot (an_temporalTranslate J A) (an_temporalTranslate H B))^d ∂μ) ∂μ := by
      simp_rw [hleft, integral_const, probReal_univ, one_smul]
    _ = ∫ J, ∑ w : Fin d → an_SliceCoords g L,
          an_tensorSlice d (an_temporalTranslate J A) w * an_avgTensorSlice haar d B w ∂μ := by
      apply integral_congr_ae
      filter_upwards with J
      simp_rw [an_sliceDot_power]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, an_avgTensorSlice, μ]
      · intro w _
        exact (hint B w).const_mul _
    _ = _ := by
      rw [integral_finsetSum]
      · simp_rw [integral_mul_const, an_avgTensorSlice, μ]
      · intro w _
        exact (hint A w).mul_const _

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_Haar_slice_power_gram



noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def an_halfWilson {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ)
    (A : ASpatial L × Fin 3 → g.image) : ℝ := Real.exp (-β * arSliceEnergy A / 2)

def an_degreeWilsonPrefactor {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ) (d : ℕ) : ℝ :=
  Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ)) * an_taylorWeight β g.n d

def an_WilsonTaylorFeature {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) (d : ℕ) (w : Fin d → an_SliceCoords g L)
    (A : ASpatial L × Fin 3 → g.image) : ℝ :=
  Real.sqrt (an_degreeWilsonPrefactor (g := g) (L := L) β d) *
      an_halfWilson β A * an_avgTensorSlice haar d A w

def an_WilsonTaylorTrunc {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) (N : ℕ)
    (A B : ASpatial L × Fin 3 → g.image) : ℝ :=
  ∫ H : ASpatial L → g.image, an_halfWilson β A * an_halfWilson β B *
    Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ)) *
    (∑ d ∈ Finset.range N, an_taylorWeight β g.n d * (an_sliceDot A (an_temporalTranslate H B))^d)
    ∂(Measure.pi fun _ => haar)

theorem an_WilsonTaylorTrunc_features {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) (A B : ASpatial L × Fin 3 → g.image) :
    an_WilsonTaylorTrunc β haar N A B =
      ∑ d ∈ Finset.range N, ∑ w : Fin d → an_SliceCoords g L,
        an_WilsonTaylorFeature β haar d w A * an_WilsonTaylorFeature β haar d w B := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (ASpatial L → g.image) := Pi.opensMeasurableSpace
  unfold an_WilsonTaylorTrunc
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, an_Haar_slice_power_gram, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro w _
    have hk : 0 ≤ an_degreeWilsonPrefactor (g := g) (L := L) β d :=
      mul_nonneg (Real.exp_pos _).le (an_taylorWeight_nonneg hβ _ _)
    unfold an_WilsonTaylorFeature
    have hs := Real.sq_sqrt hk
    unfold an_degreeWilsonPrefactor at hs ⊢
    linear_combination
      -(an_halfWilson β A * an_halfWilson β B * an_avgTensorSlice haar d A w * an_avgTensorSlice haar d B w) * hs
  · intro d _
    have hcont : Continuous (fun H : ASpatial L → g.image =>
        an_taylorWeight β g.n d * (an_sliceDot A (an_temporalTranslate H B))^d) := by
      simp_rw [an_sliceDot_power]
      apply Continuous.const_mul
      exact continuous_finsetSum _ fun w _ =>
        continuous_const.mul (an_continuous_temporal_tensor d B w)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem an_WilsonTaylorTrunc_shell {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) (A B : ASpatial L × Fin 3 → g.image) :
    an_WilsonTaylorTrunc β haar (N+1) A B - an_WilsonTaylorTrunc β haar N A B =
      ∑ w : Fin N → an_SliceCoords g L, an_WilsonTaylorFeature β haar N w A *
        an_WilsonTaylorFeature β haar N w B := by
  rw [an_WilsonTaylorTrunc_features β hβ, an_WilsonTaylorTrunc_features β hβ,
    Finset.sum_range_succ]
  ring

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_features
#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_shell




noncomputable section
open MeasureTheory
open scoped BigOperators Topology
namespace YangMills.PurityGap

theorem an_pubDefect_nonneg (g : GaugeGroup) (p : g.image) : 0 ≤ aDefect g p := by
  unfold aDefect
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

theorem an_sliceEnergy_nonneg {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A : ASpatial L × Fin 3 → g.image) : 0 ≤ arSliceEnergy A := by
  unfold arSliceEnergy
  apply Finset.sum_nonneg
  intro x _
  unfold arSpatialDefect
  exact add_nonneg (add_nonneg (an_pubDefect_nonneg _ _) (an_pubDefect_nonneg _ _)) (an_pubDefect_nonneg _ _)

def an_dotEnvelope {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ) : ℝ :=
  (β / ((g.n+1 : ℕ) : ℝ)) * (Fintype.card (an_SliceCoords g L) : ℝ)

theorem an_WilsonTaylorTrunc_uniform_error {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (N : ℕ) (hN : an_dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2)
    (A B : ASpatial L × Fin 3 → g.image) :
    |arKernel β haar A B - an_WilsonTaylorTrunc β haar N A B| ≤
      (an_dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (ASpatial L → g.image) := Pi.opensMeasurableSpace
  let μ : Measure (ASpatial L → g.image) := Measure.pi fun _ => haar
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L => haar))
  let p := an_halfWilson β A * an_halfWilson β B * Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ))
  have hp0 : 0 ≤ p := by dsimp [p, an_halfWilson]; positivity
  have hhalf (X : ASpatial L × Fin 3 → g.image) : an_halfWilson β X ≤ 1 := by
    unfold an_halfWilson
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
      (an_sliceEnergy_nonneg X)) (by norm_num)
  have hp1 : p ≤ 1 := by
    have he : Real.exp (-β * (Fintype.card (ASpatial L × Fin 3) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity))
    have hh : an_halfWilson β A * an_halfWilson β B ≤ 1 :=
      mul_le_one₀ (hhalf A) (by unfold an_halfWilson; positivity) (hhalf B)
    exact mul_le_one₀ hh (Real.exp_pos _).le he
  let f : (ASpatial L → g.image) → ℝ :=
    fun H => (β / ((g.n+1 : ℕ) : ℝ)) * an_sliceDot A (an_temporalTranslate H B)
  have hcont : Continuous f := by
    unfold f
    apply Continuous.const_mul
    have hh (H : ASpatial L → g.image) :
        an_sliceDot A (an_temporalTranslate H B) =
          ∑ w : Fin 1 → an_SliceCoords g L, an_tensorSlice 1 A w *
            an_tensorSlice 1 (an_temporalTranslate H B) w := by
      simpa only [pow_one] using an_sliceDot_power A (an_temporalTranslate H B) 1
    simp_rw [hh]
    exact continuous_finsetSum _ fun w _ =>
      continuous_const.mul (an_continuous_temporal_tensor 1 B w)
  let t (x : ℝ) : ℝ := ∑ d ∈ Finset.range N, x^d / d.factorial
  have hct : Continuous t := by unfold t; fun_prop
  have hi1 : Integrable (fun H => p * Real.exp (f H)) μ := (continuous_const.mul (Real.continuous_exp.comp hcont) :
      Continuous (fun H => p * Real.exp (f H))).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun H => p * t (f H)) μ := (continuous_const.mul (hct.comp hcont) :
      Continuous (fun H => p * t (f H))).integrable_of_hasCompactSupport
        (μ := μ) (HasCompactSupport.of_compactSpace _)
  have htrunc (H : ASpatial L → g.image) :
      (∑ d ∈ Finset.range N, an_taylorWeight β g.n d * an_sliceDot A (an_temporalTranslate H B)^d) =
        t (f H) := by
    unfold t f an_taylorWeight
    simp_rw [mul_pow]
    apply Finset.sum_congr rfl
    intro d _
    ring
  unfold arKernel an_WilsonTaylorTrunc
  simp_rw [an_balancedRibbonWeight_dot, htrunc]
  change |(∫ H, p * Real.exp (f H) ∂μ) - (∫ H, p * t (f H) ∂μ)| ≤ _
  have hsub := integral_sub hi1 hi2
  change (∫ H, p * Real.exp (f H) - p * t (f H) ∂μ) =
    (∫ H, p * Real.exp (f H) ∂μ) - (∫ H, p * t (f H) ∂μ) at hsub
  rw [← hsub, ← Real.norm_eq_abs]
  have hbound := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun H => p * Real.exp (f H) - p * t (f H))
    (C := (an_dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2)
  rw [probReal_univ, mul_one] at hbound
  apply hbound
  filter_upwards with H
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hp0]
  have hx : |f H| ≤ an_dotEnvelope (g := g) (L := L) β := by
    unfold f an_dotEnvelope
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (an_sliceDot_abs_bound A (an_temporalTranslate H B)) (by positivity)
  have ht := an_real_exp_range_error _ _ N hx hN
  exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans ht

theorem an_WilsonTaylorTrunc_shell_psd {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) {I : Type*} [Fintype I]
    (sample : I → (ASpatial L × Fin 3 → g.image)) :
    Matrix.PosSemidef (fun i j => an_WilsonTaylorTrunc β haar (N+1) (sample i) (sample j) -
      an_WilsonTaylorTrunc β haar N (sample i) (sample j)) := by
  classical
  let X : Matrix (Fin N → an_SliceCoords g L) I ℝ :=
    fun w i => an_WilsonTaylorFeature β haar N w (sample i)
  have he : (fun i j => an_WilsonTaylorTrunc β haar (N+1) (sample i) (sample j) -
      an_WilsonTaylorTrunc β haar N (sample i) (sample j)) = X.conjTranspose * X := by
    funext i j
    rw [an_WilsonTaylorTrunc_shell β hβ]
    simp [Matrix.mul_apply, X]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self X

theorem an_WilsonTaylorTrunc_uniform_tendsto {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    TendstoUniformly (fun N (AB : (ASpatial L × Fin 3 → g.image) ×
      (ASpatial L × Fin 3 → g.image)) => an_WilsonTaylorTrunc β haar N AB.1 AB.2)
      (fun AB => arKernel β haar AB.1 AB.2) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let B0 : ℝ := an_dotEnvelope (g := g) (L := L) β
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * B0)
  have ht := (an_taylorTail_tendsto_zero B0).eventually_lt_const hε
  filter_upwards [ht, Filter.eventually_ge_atTop K] with N hN hNK AB
  have hc : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNK
  have hd : B0 / ((N+1 : ℕ) : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    linarith
  rw [Real.dist_eq]
  exact (an_WilsonTaylorTrunc_uniform_error β hβ haar N hd AB.1 AB.2).trans_lt hN

theorem an_WilsonTaylorTrunc_form_order {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {n m : ℕ} (hm : n ≤ m) {I : Type*} [Fintype I]
    (sample : I → (ASpatial L × Fin 3 → g.image)) :
    Matrix.PosSemidef (fun i j => an_WilsonTaylorTrunc β haar m (sample i) (sample j) -
      an_WilsonTaylorTrunc β haar n (sample i) (sample j)) := by
  classical
  induction hm with
  | refl =>
    convert (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix I I ℝ)) using 1
    ext i j
    simp
  | @step m _ ih =>
    have hh := ih.add (an_WilsonTaylorTrunc_shell_psd β hβ haar m sample)
    convert hh using 1
    ext i j
    simp only [Matrix.add_apply]
    ring

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_uniform_error
#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_shell_psd
#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_uniform_tendsto

#print axioms YangMills.PurityGap.an_WilsonTaylorTrunc_form_order




noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

abbrev an_WilsonSlice (g : GaugeGroup) (L : Fin 3 → ℕ+) := ASpatial L × Fin 3 → g.image

def an_wilsonSpatialHaar {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (haar : Measure g.image) : Measure (an_WilsonSlice g L) :=
  Measure.pi fun _ => haar

theorem an_tensorSlice_norm_le_one {g : GaugeGroup} {L : Fin 3 → ℕ+} (d : ℕ)
    (A : an_WilsonSlice g L) (w : Fin d → an_SliceCoords g L) :
    ‖an_tensorSlice d A w‖ ≤ 1 := by
  unfold an_tensorSlice
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by
    rw [Real.norm_eq_abs]
    exact an_gaugeCoord_abs_le_one _ _ _

theorem an_continuous_spatial_tensor {g : GaugeGroup} {L : Fin 3 → ℕ+} (d : ℕ)
    (H : ASpatial L → g.image) (w : Fin d → an_SliceCoords g L) :
    Continuous (fun A : an_WilsonSlice g L => an_tensorSlice d (an_temporalTranslate H A) w) := by
  unfold an_tensorSlice
  apply continuous_finsetProd _
  intro i _
  apply (an_continuous_gaugeCoord g ((w i).2)).comp
  unfold an_temporalTranslate
  fun_prop

theorem an_continuous_avgTensorSlice {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → an_SliceCoords g L) :
    Continuous (fun A : an_WilsonSlice g L => an_avgTensorSlice haar d A w) := by
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (ASpatial L → g.image) := Pi.opensMeasurableSpace
  unfold an_avgTensorSlice
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro A
    exact (an_continuous_temporal_tensor d A w).aestronglyMeasurable
  · intro A
    exact Filter.Eventually.of_forall fun H => an_tensorSlice_norm_le_one d (an_temporalTranslate H A) w
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun H => an_continuous_spatial_tensor d H w

theorem an_continuous_WilsonTaylorFeature {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → an_SliceCoords g L) :
    Continuous (an_WilsonTaylorFeature (g := g) (L := L) β haar d w) := by
  have hh : Continuous (an_halfWilson (g := g) (L := L) β) := by
    unfold an_halfWilson
    exact Real.continuous_exp.comp (((arContinuous_slice g L).const_mul (-β)).div_const 2)
  exact (continuous_const.mul hh).mul (an_continuous_avgTensorSlice haar d w)

theorem an_memLp_WilsonTaylorFeature {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → an_SliceCoords g L) :
    MemLp (an_WilsonTaylorFeature (g := g) (L := L) β haar d w) 2 (an_wilsonSpatialHaar haar) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (an_WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure (an_wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  exact (an_continuous_WilsonTaylorFeature β haar d w).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_continuous_avgTensorSlice
#print axioms YangMills.PurityGap.an_continuous_WilsonTaylorFeature
#print axioms YangMills.PurityGap.an_memLp_WilsonTaylorFeature



noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

abbrev an_WilsonFeatureIndex (g : GaugeGroup) (L : Fin 3 → ℕ+) :=
  Σ d : ℕ, Fin d → an_SliceCoords g L

def an_wilsonFeatureSet (g : GaugeGroup) (L : Fin 3 → ℕ+) (N : ℕ) :
    Finset (an_WilsonFeatureIndex g L) :=
  (Finset.range N).sigma (fun _ => Finset.univ)

abbrev an_WilsonHilbert (g : GaugeGroup) (L : Fin 3 → ℕ+) (haar : Measure g.image) :=
  Lp ℝ 2 (an_wilsonSpatialHaar (L := L) haar)

def an_wilsonFeatureLp {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (i : an_WilsonFeatureIndex g L) : an_WilsonHilbert g L haar :=
  (an_memLp_WilsonTaylorFeature β haar i.1 i.2).toLp _

theorem an_wilsonFeatureLp_ae {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (i : an_WilsonFeatureIndex g L) :
    (an_wilsonFeatureLp β haar i : an_WilsonSlice g L → ℝ) =ᵐ[an_wilsonSpatialHaar haar]
      an_WilsonTaylorFeature β haar i.1 i.2 :=
  (an_memLp_WilsonTaylorFeature β haar i.1 i.2).coeFn_toLp

def an_wilsonTruncOp {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (N : ℕ) :
    an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar := by
  letI : IsProbabilityMeasure (an_wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  exact featureOperator (an_wilsonSpatialHaar haar) (an_wilsonFeatureSet g L N)
    (an_wilsonFeatureLp β haar)

theorem an_wilsonTruncOp_rep {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ) (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (N : ℕ) (f : an_WilsonHilbert g L haar) :
    (fun x => (an_wilsonTruncOp β haar N f) x) =ᵐ[an_wilsonSpatialHaar haar]
      (fun x => ∫ y, an_WilsonTaylorTrunc β haar N x y * f y ∂(an_wilsonSpatialHaar haar)) := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  let s := an_wilsonFeatureSet g L N
  let φ := an_wilsonFeatureLp (g := g) (L := L) β haar
  have hc : ∀ᵐ x ∂μ, ∀ i ∈ s, φ i x = an_WilsonTaylorFeature β haar i.1 i.2 x :=
    (ae_ball_iff s.countable_toSet).2 fun i _ => an_wilsonFeatureLp_ae β haar i
  filter_upwards [featureOperator_rep μ s φ f, hc] with x hx hcx
  change (featureOperator μ s φ f) x = _
  rw [hx]
  apply integral_congr_ae
  filter_upwards [hc] with y hcy
  congr 1
  rw [an_WilsonTaylorTrunc_features β hβ]
  calc
    (∑ i ∈ s, φ i x * φ i y) =
      ∑ i ∈ s, an_WilsonTaylorFeature β haar i.1 i.2 x * an_WilsonTaylorFeature β haar i.1 i.2 y := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcx i hi, hcy i hi]
    _ = _ := Finset.sum_sigma _ _ _

theorem an_wilsonTruncOp_positive {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (N : ℕ)
    (f : an_WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (an_wilsonTruncOp β haar N f) := by
  letI : IsProbabilityMeasure (an_wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  exact featureOperator_positive (an_wilsonSpatialHaar haar) (an_wilsonFeatureSet g L N)
    (an_wilsonFeatureLp β haar) f

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonTruncOp_rep
#print axioms YangMills.PurityGap.an_wilsonTruncOp_positive



set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]

include hβ

theorem an_continuous_wilsonTaylorTrunc_joint (N : ℕ) :
    Continuous (fun z : an_WilsonSlice g L × an_WilsonSlice g L =>
      an_WilsonTaylorTrunc β haar N z.1 z.2) := by
  classical
  simp_rw [an_WilsonTaylorTrunc_features β hβ]
  exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
    ((an_continuous_WilsonTaylorFeature β haar d w).comp continuous_fst).mul
      ((an_continuous_WilsonTaylorFeature β haar d w).comp continuous_snd)

theorem an_wilsonTruncOp_sub_norm (M N : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hK : ∀ x y : an_WilsonSlice g L,
      ‖an_WilsonTaylorTrunc β haar M x y - an_WilsonTaylorTrunc β haar N x y‖ ≤ ε) :
    ‖an_wilsonTruncOp (L := L) β haar M - an_wilsonTruncOp β haar N‖ ≤ ε := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (an_WilsonSlice g L) := Pi.opensMeasurableSpace
  apply kernelOperatorNormLE μ _ (fun x y => an_WilsonTaylorTrunc β haar M x y -
    an_WilsonTaylorTrunc β haar N x y) ε hε hK
  intro f
  have hint (P : ℕ) (x : an_WilsonSlice g L) :
      Integrable (fun y => an_WilsonTaylorTrunc β haar P x y * f y) μ := by
    have hc : Continuous (fun y : an_WilsonSlice g L => an_WilsonTaylorTrunc β haar P x y) := by
      simp_rw [an_WilsonTaylorTrunc_features β hβ]
      exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
        continuous_const.mul (an_continuous_WilsonTaylorFeature β haar d w)
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact ((Lp.memLp f).integrable (by norm_num)).bdd_mul hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hC _ ⟨y,rfl⟩)
  let a := an_wilsonTruncOp (L := L) β haar M f
  let b := an_wilsonTruncOp (L := L) β haar N f
  change (fun x => (a - b) x) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub a b, an_wilsonTruncOp_rep β hβ haar M f,
    an_wilsonTruncOp_rep β hβ haar N f] with x hxa hxM hxN
  change (a - b) x = a x - b x at hxa
  change a x = _ at hxM
  change b x = _ at hxN
  have hsub := integral_sub (hint M x) (hint N x)
  change (∫ y, an_WilsonTaylorTrunc β haar M x y * f y -
    an_WilsonTaylorTrunc β haar N x y * f y ∂μ) = _ at hsub
  rw [hxa, hxM, hxN, ← hsub]
  apply integral_congr_ae
  filter_upwards with y
  ring

omit hβ [haar.IsMulLeftInvariant] in
theorem an_wilsonTruncOp_form_order (N M : ℕ) (hNM : N ≤ M) (f : an_WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (((an_wilsonTruncOp (L := L) β haar M - an_wilsonTruncOp β haar N :
      an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar) f)) := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  let s := an_wilsonFeatureSet g L N
  let t := an_wilsonFeatureSet g L M
  let φ := an_wilsonFeatureLp (g := g) (L := L) β haar
  have hst : s ⊆ t := by
    intro w hw
    simp only [s, t, an_wilsonFeatureSet, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_univ, and_true] at hw ⊢
    exact hw.trans_le hNM
  have hdiff : featureOperator μ t φ - featureOperator μ s φ = featureOperator μ (t \ s) φ := by
    unfold featureOperator
    exact sub_eq_of_eq_add (Finset.sum_sdiff hst).symm
  change 0 ≤ inner ℝ f ((featureOperator μ t φ - featureOperator μ s φ) f)
  rw [hdiff]
  exact featureOperator_positive μ (t \ s) φ f

theorem an_wilsonTruncOp_cauchy :
    CauchySeq (an_wilsonTruncOp (L := L) β haar) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hu := Metric.tendstoUniformly_iff.mp
    (an_WilsonTaylorTrunc_uniform_tendsto (L := L) β hβ haar) (ε/4) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (an_wilsonTruncOp_sub_norm β hβ haar m n (ε/2) (by linarith) ?_) (by linarith)
  intro x y
  have ha := hN m hm (x,y)
  have hb := hN n hn (x,y)
  rw [Real.dist_eq] at ha hb
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (arKernel β haar x y) _).trans
    (by rw [abs_sub_comm (an_WilsonTaylorTrunc β haar m x y)]; linarith)

def an_wilsonTransferOp : an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar :=
  Classical.choose (cauchySeq_tendsto_of_complete (an_wilsonTruncOp_cauchy (L := L) β hβ haar))

theorem an_wilsonTransferOp_tendsto :
    Tendsto (an_wilsonTruncOp (L := L) β haar) atTop (𝓝 (an_wilsonTransferOp (L := L) β hβ haar)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (an_wilsonTruncOp_cauchy (L := L) β hβ haar))

theorem an_wilsonTransferOp_form_order (N : ℕ) (f : an_WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (((an_wilsonTransferOp (L := L) β hβ haar - an_wilsonTruncOp β haar N) :
      an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar) f) := by
  let eval : (an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar) → ℝ :=
    fun A => inner ℝ f ((A - an_wilsonTruncOp (L := L) β haar N :
      an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar) f)
  have hc : Continuous eval := by
    unfold eval
    exact continuous_const.inner ((continuous_id.sub continuous_const).clm_apply continuous_const)
  have ht := (hc.tendsto _).comp (an_wilsonTransferOp_tendsto (L := L) β hβ haar)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0 : ℝ))) ht
  exact (eventually_ge_atTop N).mono (fun M hM => an_wilsonTruncOp_form_order β haar N M hM f)

theorem an_wilsonTransferOp_norm_error (N : ℕ)
    (hN : an_dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    ‖an_wilsonTransferOp (L := L) β hβ haar - an_wilsonTruncOp β haar N‖ ≤
      (an_dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  let B0 : ℝ := an_dotEnvelope (g := g) (L := L) β
  let err := fun n : ℕ => B0^n / n.factorial * 2
  obtain ⟨K, hK⟩ := exists_nat_ge (2*B0)
  have hh : 0 ≤ B0 := by unfold B0 an_dotEnvelope; positivity
  have ht := ((an_wilsonTransferOp_tendsto (L := L) β hβ haar).sub
    (tendsto_const_nhds (x := an_wilsonTruncOp (L := L) β haar N))).norm
  have he : Tendsto (fun m => err m + err N) atTop (𝓝 (err N)) := by
    simpa only [zero_add] using (an_taylorTail_tendsto_zero B0).add_const (err N)
  apply le_of_tendsto_of_tendsto ht he
  filter_upwards [eventually_ge_atTop K] with m hm
  have hc : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM : B0 / ((m+1 : ℕ) : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    linarith
  apply an_wilsonTruncOp_sub_norm β hβ haar m N (err m + err N) (by unfold err; positivity)
  intro x y
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |an_WilsonTaylorTrunc β haar m x y - arKernel β haar x y| +
        |arKernel β haar x y - an_WilsonTaylorTrunc β haar N x y| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (an_WilsonTaylorTrunc β haar m x y)]
      exact add_le_add (an_WilsonTaylorTrunc_uniform_error β hβ haar m hM x y)
        (an_WilsonTaylorTrunc_uniform_error β hβ haar N hN x y)

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonTruncOp_sub_norm
#print axioms YangMills.PurityGap.an_wilsonTruncOp_form_order
#print axioms YangMills.PurityGap.an_wilsonTransferOp_tendsto
#print axioms YangMills.PurityGap.an_wilsonTransferOp_form_order
#print axioms YangMills.PurityGap.an_wilsonTransferOp_norm_error




noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem an_rankOne_finiteSum_compact {I : Type*} (s : Finset I) (φ : I → H) :
    IsCompactOperator (∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i) : H →L[ℝ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change IsCompactOperator (0 : H → H)
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hc : IsCompactOperator (InnerProductSpace.rankOne ℝ (φ i) (φ i)) := by
      rw [InnerProductSpace.rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (φ i))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ (φ i))
    exact hc.add ih

theorem an_rankOne_finiteSum_symmetric {I : Type*} (s : Finset I) (φ : I → H) :
    (∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)).IsSymmetric := by
  classical
  intro x y
  change inner ℝ ((∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)) x) y =
    inner ℝ x ((∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)) y)
  simp only [ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => InnerProductSpace.isSymmetric_rankOne_self (φ i) x y
end

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem an_wilsonTruncOp_compact (N : ℕ) :
    IsCompactOperator (an_wilsonTruncOp (L := L) β haar N) :=
  an_rankOne_finiteSum_compact (an_wilsonFeatureSet g L N) (an_wilsonFeatureLp β haar)

theorem an_wilsonTruncOp_symmetric (N : ℕ) :
    (an_wilsonTruncOp (L := L) β haar N).IsSymmetric :=
  an_rankOne_finiteSum_symmetric (an_wilsonFeatureSet g L N) (an_wilsonFeatureLp β haar)

variable (hβ : 0 ≤ β) [haar.IsMulLeftInvariant]
include hβ

theorem an_wilsonTransferOp_compact :
    IsCompactOperator (an_wilsonTransferOp (L := L) β hβ haar) :=
  isCompactOperator_of_tendsto (an_wilsonTransferOp_tendsto (L := L) β hβ haar)
    (Eventually.of_forall (an_wilsonTruncOp_compact (L := L) β haar))

theorem an_wilsonTransferOp_symmetric :
    (an_wilsonTransferOp (L := L) β hβ haar).IsSymmetric := by
  intro x y
  let Tn := an_wilsonTruncOp (L := L) β haar
  let T := an_wilsonTransferOp (L := L) β hβ haar
  have ht := an_wilsonTransferOp_tendsto (L := L) β hβ haar
  have hx : Tendsto (fun n => Tn n x) atTop (𝓝 (T x)) :=
    ((continuous_id.clm_apply continuous_const : Continuous (fun A : an_WilsonHilbert g L haar →L[ℝ]
        an_WilsonHilbert g L haar => A x)).tendsto T).comp ht
  have hy : Tendsto (fun n => Tn n y) atTop (𝓝 (T y)) :=
    ((continuous_id.clm_apply continuous_const : Continuous (fun A : an_WilsonHilbert g L haar →L[ℝ]
        an_WilsonHilbert g L haar => A y)).tendsto T).comp ht
  exact tendsto_nhds_unique
    (hx.inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner hy).congr fun n => (an_wilsonTruncOp_symmetric β haar n x y).symm)

theorem an_wilsonTransferOp_pos (x : an_WilsonHilbert g L haar) :
    0 ≤ inner ℝ x (an_wilsonTransferOp β hβ haar x) := by
  have h := an_wilsonTransferOp_form_order β hβ haar 0 x
  have h' := an_wilsonTruncOp_positive β haar 0 x
  rw [ContinuousLinearMap.sub_apply, inner_sub_right] at h
  linarith

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonTruncOp_compact
#print axioms YangMills.PurityGap.an_wilsonTransferOp_compact
#print axioms YangMills.PurityGap.an_wilsonTransferOp_symmetric
#print axioms YangMills.PurityGap.an_wilsonTransferOp_pos



noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]

def an_wilsonTruncData (N : ℕ) : PositiveSpectralData (an_wilsonTruncOp (L := L) β haar N) :=
  compactSpectralData _ (an_wilsonTruncOp_compact β haar N)
    (an_wilsonTruncOp_symmetric β haar N) (an_wilsonTruncOp_positive β haar N)

def an_wilsonTransferData : PositiveSpectralData (an_wilsonTransferOp (L := L) β hβ haar) :=
  compactSpectralData _ (an_wilsonTransferOp_compact β haar hβ)
    (an_wilsonTransferOp_symmetric β haar hβ) (an_wilsonTransferOp_pos β haar hβ)

theorem an_wilsonCompactMonotoneSpectralTrace (P : ℕ) (hP : 2 ≤ P) :
    (∀ k, Monotone (fun n => (an_wilsonTruncData (L := L) β haar n).value k) ∧
      Tendsto (fun n => (an_wilsonTruncData (L := L) β haar n).value k) atTop
        (𝓝 ((an_wilsonTransferData (L := L) β hβ haar).value k))) ∧
    Monotone (fun n => ∑' k, (ENNReal.ofReal ((an_wilsonTruncData (L := L) β haar n).value k))^P) ∧
    Tendsto (fun n => ∑' k, (ENNReal.ofReal ((an_wilsonTruncData (L := L) β haar n).value k))^P) atTop
      (𝓝 (∑' k, (ENNReal.ofReal ((an_wilsonTransferData (L := L) β hβ haar).value k))^P)) := by
  let A := an_wilsonTruncOp (L := L) β haar
  let T := an_wilsonTransferOp (L := L) β hβ haar
  let δ : ℕ → ℝ := fun n => ‖T - A n‖
  have ht : Tendsto A atTop (𝓝 T) := an_wilsonTransferOp_tendsto (L := L) β hβ haar
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, δ] using
      (tendsto_const_nhds.sub ht (a := T)).norm
  have hm (n m : ℕ) (h : n ≤ m) (x : an_WilsonHilbert g L haar) :
      inner ℝ x (A n x) ≤ inner ℝ x (A m x) := by
    have hh := an_wilsonTruncOp_form_order β haar n m h x
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hh
    exact sub_nonneg.mp hh
  have hu (n : ℕ) (x : an_WilsonHilbert g L haar) :
      inner ℝ x (A n x) ≤ inner ℝ x (T x) := by
    have hh := an_wilsonTransferOp_form_order β hβ haar n x
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hh
    exact sub_nonneg.mp hh
  have hl (n : ℕ) (x : an_WilsonHilbert g L haar) :
      inner ℝ x (T x) ≤ inner ℝ x (A n x) + δ n * ‖x‖^2 := by
    let D : an_WilsonHilbert g L haar →L[ℝ] an_WilsonHilbert g L haar := T - A n
    have hb : inner ℝ x (D x) ≤ δ n * ‖x‖^2 := calc
      _ ≤ ‖x‖ * ‖D x‖ := real_inner_le_norm x (D x)
      _ ≤ ‖x‖ * (‖D‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg x)
      _ = _ := by unfold D δ; ring
    change inner ℝ x ((T - A n) x) ≤ _ at hb
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hb
    linarith
  exact compactMonotoneSpectralTrace A T (an_wilsonTruncOp_compact β haar)
    (an_wilsonTruncOp_symmetric β haar) (an_wilsonTruncOp_positive β haar)
    (an_wilsonTransferOp_compact β haar hβ) (an_wilsonTransferOp_symmetric β haar hβ)
    (an_wilsonTransferOp_pos β haar hβ) δ (fun _ => norm_nonneg _) hδ hm hu hl P hP
end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonCompactMonotoneSpectralTrace



noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace YangMills.PurityGap

theorem an_wilsonTruncatedCycle_tendsto_partition {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ}
    [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] :
    Tendsto (fun n => ∫ x : ZMod M → an_WilsonSlice g L,
      (∏ i, an_WilsonTaylorTrunc β haar n (x i) (x (i+1)))
      ∂Measure.pi (fun _ => an_wilsonSpatialHaar haar)) atTop
      (𝓝 (arPartition g L M β haar)) := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ASpatial L × Fin 3) := Finite.to_countable
  letI : Countable (ZMod M) := Finite.to_countable
  letI : OpensMeasurableSpace (an_WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (ZMod M → an_WilsonSlice g L) := Pi.opensMeasurableSpace
  let next := Equiv.addRight (1 : ZMod M)
  let K := an_WilsonTaylorTrunc (L := L) β haar
  let k := arKernel (L := L) β haar
  have hu : TendstoUniformly (fun n (z : an_WilsonSlice g L × an_WilsonSlice g L) => K n z.1 z.2)
      (fun z => k z.1 z.2) atTop := an_WilsonTaylorTrunc_uniform_tendsto β hβ haar
  have hC (n : ℕ) : Continuous (fun z : an_WilsonSlice g L × an_WilsonSlice g L => K n z.1 z.2) :=
    an_continuous_wilsonTaylorTrunc_joint β hβ haar n
  have hk := hu.continuous (Eventually.of_forall hC).frequently
  obtain ⟨C,hC'⟩ := (isCompact_range hk).isBounded.exists_norm_le
  have hbound (x y : an_WilsonSlice g L) : ‖k x y‖ ≤ C := hC' _ ⟨(x,y),rfl⟩
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hbound (fun _ => 1) (fun _ => 1))
  have hone := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 hone
  rw [arPartition_kernel]
  apply (tendsto_add_atTop_iff_nat N).1
  apply finiteCycleLimit μ next (fun n => K (n+N)) k (B := C+1) (by linarith)
  · intro n
    apply Continuous.aestronglyMeasurable
    apply continuous_finsetProd _
    intro t _
    change Continuous (fun x : ZMod M → an_WilsonSlice g L =>
      an_WilsonTaylorTrunc β haar (n+N) (x t) (x (next t)))
    simp_rw [an_WilsonTaylorTrunc_features β hβ]
    have ha := (continuous_apply t : Continuous (fun x : ZMod M → an_WilsonSlice g L => x t))
    have hb := (continuous_apply (next t) :
      Continuous (fun x : ZMod M → an_WilsonSlice g L => x (next t)))
    exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
      ((an_continuous_WilsonTaylorFeature β haar d w).comp ha).mul
        ((an_continuous_WilsonTaylorFeature β haar d w).comp hb)
  · intro n x y
    have hh := hN (n+N) (Nat.le_add_left N n) (x,y)
    have hdist : ‖K (n+N) x y - k x y‖ < 1 := by
      simpa only [dist_comm, dist_eq_norm] using hh
    calc
      _ ≤ ‖K (n+N) x y - k x y‖ + ‖k x y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (K (n+N) x y - k x y) (k x y)
      _ ≤ _ := by linarith [hbound x y]
  · intro x y
    exact (hu.tendsto_at (x,y)).comp (tendsto_add_atTop_nat N)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonTruncatedCycle_tendsto_partition



noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace YangMills.PurityGap

theorem an_zmod_finRotate (M : ℕ) [NeZero M] (t : Fin M) :
    ZMod.finEquiv M (finRotate M t) = ZMod.finEquiv M t + 1 := by
  rw [← map_one (ZMod.finEquiv M), ← map_add]
  congr 1
  cases M with
  | zero => exact Fin.elim0 t
  | succ n =>
    by_cases h : t = Fin.last n
    · subst t
      rw [finRotate_last]
      apply Fin.ext
      simp [Fin.val_add_one]
    · obtain ⟨t,ht⟩ := t
      have hh : t < n := by
        by_contra! htn
        apply h
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ ht) htn
      rw [finRotate_of_lt hh]
      apply Fin.ext
      rw [Fin.val_add_one, if_neg h]

theorem an_cycleZMod_eq_cycleFin {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (M : ℕ) [NeZero M] (K : X → X → ℝ) :
    (∫ x : ZMod M → X, (∏ t, K (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
      ∫ x : Fin M → X, (∏ t, K (x t) (x (finRotate M t))) ∂Measure.pi (fun _ => μ) := by
  let e := (ZMod.finEquiv M).toEquiv
  let me := MeasurableEquiv.piCongrLeft (fun _ : Fin M => X) e.symm
  have hm : MeasurePreserving me (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin M => μ) e.symm
  rw [← hm.integral_comp' (fun x : Fin M → X => ∏ t, K (x t) (x (finRotate M t)))]
  apply integral_congr_ae
  filter_upwards with x
  have hh (t : Fin M) : me x t = x (e t) := by
    have hc := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ => X) x (e t)
    rw [e.symm_apply_apply] at hc
    exact hc
  simp_rw [hh]
  rw [← e.prod_comp (fun t : ZMod M => K (x t) (x (t+1)))]
  apply Finset.prod_congr rfl
  intro t _
  rw [show e (finRotate M t) = e t + 1 from an_zmod_finRotate M t]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_cycleZMod_eq_cycleFin



noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace YangMills.PurityGap

abbrev an_WilsonFinFeatures (g : GaugeGroup) (L : Fin 3 → ℕ+) (N : ℕ) :=
  {i : an_WilsonFeatureIndex g L // i ∈ an_wilsonFeatureSet g L N}

theorem an_wilsonCycleTrunc_selected {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (N : ℕ) (hM : 2 ≤ M) :
    ENNReal.ofReal (∫ x : ZMod M → an_WilsonSlice g L, (∏ i, an_WilsonTaylorTrunc β haar N (x i) (x (i+1)))
      ∂Measure.pi (fun _ => an_wilsonSpatialHaar haar)) =
      ∑' k, (ENNReal.ofReal ((an_wilsonTruncData (L := L) β haar N).value k))^M := by
  classical
  let μ : Measure (an_WilsonSlice g L) := an_wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ASpatial L × Fin 3 => haar))
  letI : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let φ : an_WilsonFinFeatures g L N → an_WilsonSlice g L → ℝ :=
    fun i => an_WilsonTaylorFeature β haar i.val.1 i.val.2
  have hp (i : an_WilsonFinFeatures g L N) : MemLp (φ i) 2 μ :=
    an_memLp_WilsonTaylorFeature β haar i.val.1 i.val.2
  have hi (i j : an_WilsonFinFeatures g L N) : Integrable (fun z => φ i z * φ j z) μ :=
    (hp i).integrable_mul (hp j)
  have he (A B : an_WilsonSlice g L) :
      an_WilsonTaylorTrunc β haar N A B = ∑ i : an_WilsonFinFeatures g L N, φ i A * φ i B := by
    rw [an_WilsonTaylorTrunc_features β hβ]
    have hh := Finset.sum_attach (s := an_wilsonFeatureSet g L N)
      (f := fun i => an_WilsonTaylorFeature β haar i.1 i.2 A * an_WilsonTaylorFeature β haar i.1 i.2 B)
    unfold an_wilsonFeatureSet at hh
    rw [Finset.sum_sigma] at hh
    exact hh.symm
  have hT : an_wilsonTruncOp (L := L) β haar N =
      featureOperator μ Finset.univ (fun i => (hp i).toLp (φ i)) := by
    change (∑ i ∈ an_wilsonFeatureSet g L N, InnerProductSpace.rankOne ℝ
      (an_wilsonFeatureLp β haar i) (an_wilsonFeatureLp β haar i)) =
      (∑ i : an_WilsonFinFeatures g L N, InnerProductSpace.rankOne ℝ
        (an_wilsonFeatureLp β haar i.val) (an_wilsonFeatureLp β haar i.val))
    exact (Finset.sum_attach (s := an_wilsonFeatureSet g L N)
      (f := fun i => InnerProductSpace.rankOne ℝ (an_wilsonFeatureLp β haar i)
        (an_wilsonFeatureLp β haar i))).symm
  let D := an_wilsonTruncData (L := L) β haar N
  change ENNReal.ofReal (∫ x : ZMod M → an_WilsonSlice g L, (∏ i,
    an_WilsonTaylorTrunc β haar N (x i) (x (i+1))) ∂Measure.pi (fun _ => μ)) = _
  rw [an_cycleZMod_eq_cycleFin μ M]
  simp_rw [he]
  rw [periodicGramTrace μ φ hi M hM]
  exact finiteGramTraceSelected μ φ hp _ hT (an_wilsonTruncOp_symmetric β haar N)
    D.B (fun j => j.1) D.eigen D.finiteAbove M (by omega)

theorem an_rectangularWilsonPartition_spectralTrace {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ}
    [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (hM : 2 ≤ M) :
    ENNReal.ofReal (arPartition g L M β haar) =
      ∑' k, (ENNReal.ofReal ((an_wilsonTransferData (L := L) β hβ haar).value k))^M := by
  have h₁ := (ENNReal.continuous_ofReal.tendsto _).comp
    (an_wilsonTruncatedCycle_tendsto_partition (L := L) (M := M) β hβ haar)
  have h₂ := (an_wilsonCompactMonotoneSpectralTrace (L := L) β hβ haar M hM).2.2
  exact tendsto_nhds_unique
    (h₁.congr (fun n => an_wilsonCycleTrunc_selected β hβ haar n hM)) h₂

end YangMills.PurityGap
#print axioms YangMills.PurityGap.an_wilsonCycleTrunc_selected
#print axioms YangMills.PurityGap.an_rectangularWilsonPartition_spectralTrace

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace YangMills.PurityGap

theorem aPartition_spectralTrace {g : GaugeGroup} (L : Fin 3 → ℕ+) (M : ℕ+)
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (hM : 2 ≤ M.val) :
    ENNReal.ofReal (aPartition g (aExtents L M) β haar) =
      ∑' k, (ENNReal.ofReal ((an_wilsonTransferData (L := L) β hβ haar).value k))^M.val := by
  rw [aPartition_at_rect]
  exact an_rectangularWilsonPartition_spectralTrace β hβ haar hM

#print axioms aPartition_spectralTrace
end YangMills.PurityGap

