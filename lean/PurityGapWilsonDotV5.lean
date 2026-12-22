import PurityGapWilsonKernelV5

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix Topology
namespace YangMills.PurityGap

abbrev GaugeEntry (g : GaugeGroup) := Fin (g.n+1) × Fin (g.n+1)
abbrev GaugeCoord (g : GaugeGroup) := GaugeEntry g × Bool

def gaugeCoord (g : GaugeGroup) (A : g.image) (k : GaugeCoord g) : ℝ :=
  if k.2 then (A.val.val k.1.1 k.1.2).im else (A.val.val k.1.1 k.1.2).re

theorem public_trace_dot (g : GaugeGroup) (A B : g.image) :
    (A * B⁻¹).val.val.trace.re =
      ∑ k : GaugeCoord g, gaugeCoord g A k * gaugeCoord g B k := by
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
  simp [gaugeCoord, add_comm]

abbrev SliceCoords (g : GaugeGroup) (L : ℕ) := (Spatial L × Fin 3) × GaugeCoord g

def sliceDot {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A B : Spatial L × Fin 3 → g.image) : ℝ :=
  ∑ k : SliceCoords g L, gaugeCoord g (A k.1) k.2 * gaugeCoord g (B k.1) k.2

def temporalTranslate {g : GaugeGroup} {L : ℕ}
    (H : Spatial L → g.image) (B : Spatial L × Fin 3 → g.image) :
    Spatial L × Fin 3 → g.image :=
  fun xi => H xi.1 * B xi * (H (xi.1 + Pi.single xi.2 1))⁻¹

theorem ribbonEnergy_dot {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A B : Spatial L × Fin 3 → g.image) (H : Spatial L → g.image) :
    ribbonEnergy A B H = (Fintype.card (Spatial L × Fin 3) : ℝ) -
      sliceDot A (temporalTranslate H B) / ((g.n+1 : ℕ) : ℝ) := by
  classical
  unfold ribbonEnergy
  change (∑ x, ∑ i : Fin 3, pubDefect g (A (x,i) * (temporalTranslate H B (x,i))⁻¹)) = _
  rw [← Fintype.sum_prod_type (fun xi : Spatial L × Fin 3 =>
    pubDefect g (A xi * (temporalTranslate H B xi)⁻¹))]
  simp only [pubDefect, public_trace_dot, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  unfold sliceDot
  simp only [Fintype.sum_prod_type, Finset.card_univ, div_eq_mul_inv, ← Finset.sum_mul]

theorem balancedRibbonWeight_dot {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (A B : Spatial L × Fin 3 → g.image) (H : Spatial L → g.image) :
    balancedRibbonWeight β A B H =
      Real.exp (-β * sliceEnergy A / 2) * Real.exp (-β * sliceEnergy B / 2) *
      Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ)) *
      Real.exp ((β / ((g.n+1 : ℕ) : ℝ)) * sliceDot A (temporalTranslate H B)) := by
  unfold balancedRibbonWeight
  rw [ribbonEnergy_dot, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

def tensorSlice {g : GaugeGroup} {L : ℕ} (d : ℕ)
    (A : Spatial L × Fin 3 → g.image) (w : Fin d → SliceCoords g L) : ℝ :=
  ∏ i, gaugeCoord g (A (w i).1) (w i).2

theorem sliceDot_power {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A B : Spatial L × Fin 3 → g.image) (d : ℕ) :
    sliceDot A B ^ d =
      ∑ w : Fin d → SliceCoords g L, tensorSlice d A w * tensorSlice d B w := by
  classical
  conv_lhs => rw [← Fin.prod_const]
  unfold sliceDot tensorSlice
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

def taylorWeight (β : ℝ) (n d : ℕ) : ℝ :=
  (β / ((n+1 : ℕ) : ℝ)) ^ d / d.factorial

theorem taylorWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (n d : ℕ) :
    0 ≤ taylorWeight β n d := by
  unfold taylorWeight
  positivity

theorem finiteTaylorSlice_gram {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ) (N : ℕ)
    (A B : Spatial L × Fin 3 → g.image) :
    (∑ d ∈ Finset.range N, ((β / ((g.n+1 : ℕ) : ℝ)) * sliceDot A B)^d / d.factorial) =
      ∑ d ∈ Finset.range N, taylorWeight β g.n d *
        ∑ w : Fin d → SliceCoords g L, tensorSlice d A w * tensorSlice d B w := by
  classical
  apply Finset.sum_congr rfl
  intro d _
  rw [← sliceDot_power]
  unfold taylorWeight
  rw [mul_pow]
  ring

theorem real_exp_range_error (B x : ℝ) (N : ℕ)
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

theorem public_trace_conjugate (g : GaugeGroup) (H X : g.image) :
    (H * X * H⁻¹).val.val.trace.re = X.val.val.trace.re := by
  change (((H.val.val : Matrix _ _ ℂ) * X.val.val) * (H⁻¹).val.val).trace.re = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  have h : ((H⁻¹).val.val : Matrix _ _ ℂ) * H.val.val = 1 := by
    change (H⁻¹ * H).val.val = 1
    rw [inv_mul_cancel]
    rfl
  rw [h, one_mul]

theorem sliceDot_temporal_invariant {g : GaugeGroup} {L : ℕ} [NeZero L]
    (H : Spatial L → g.image) (A B : Spatial L × Fin 3 → g.image) :
    sliceDot (temporalTranslate H A) (temporalTranslate H B) = sliceDot A B := by
  classical
  have expand (A' B' : Spatial L × Fin 3 → g.image) :
      sliceDot A' B' = ∑ e : Spatial L × Fin 3, (A' e * (B' e)⁻¹).val.val.trace.re := by
    unfold sliceDot
    rw [Fintype.sum_prod_type]
    simp_rw [← public_trace_dot]
  rw [expand, expand]
  apply Finset.sum_congr rfl
  rintro ⟨x,i⟩ _
  have h : temporalTranslate H A (x,i) * (temporalTranslate H B (x,i))⁻¹ =
      H x * (A (x,i) * (B (x,i))⁻¹) * (H x)⁻¹ := by
    unfold temporalTranslate
    group
  rw [h, public_trace_conjugate]

theorem taylorTail_tendsto_zero (B : ℝ) :
    Filter.Tendsto (fun N : ℕ => B^N / N.factorial * 2) Filter.atTop (𝓝 0) := by
  simpa only [zero_mul] using (Real.summable_pow_div_factorial B).tendsto_atTop_zero.mul_const (2 : ℝ)

theorem gaugeCoord_abs_le_one (g : GaugeGroup) (A : g.image) (k : GaugeCoord g) :
    |gaugeCoord g A k| ≤ 1 := by
  have hn := entry_norm_bound_of_unitary A.val.property k.1.1 k.1.2
  unfold gaugeCoord
  split
  · exact (Complex.abs_im_le_norm _).trans hn
  · exact (Complex.abs_re_le_norm _).trans hn

theorem sliceDot_abs_bound {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A B : Spatial L × Fin 3 → g.image) :
    |sliceDot A B| ≤ (Fintype.card (SliceCoords g L) : ℝ) := by
  classical
  unfold sliceDot
  rw [← Real.norm_eq_abs]
  calc
    ‖∑ k : SliceCoords g L, gaugeCoord g (A k.1) k.2 * gaugeCoord g (B k.1) k.2‖ ≤
        ∑ k : SliceCoords g L, ‖gaugeCoord g (A k.1) k.2 * gaugeCoord g (B k.1) k.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : SliceCoords g L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (gaugeCoord_abs_le_one _ _ _) (gaugeCoord_abs_le_one _ _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = _ := by simp

end YangMills.PurityGap
#print axioms YangMills.PurityGap.public_trace_dot
#print axioms YangMills.PurityGap.ribbonEnergy_dot
#print axioms YangMills.PurityGap.balancedRibbonWeight_dot
#print axioms YangMills.PurityGap.finiteTaylorSlice_gram
#print axioms YangMills.PurityGap.real_exp_range_error

#print axioms YangMills.PurityGap.sliceDot_temporal_invariant
#print axioms YangMills.PurityGap.taylorTail_tendsto_zero

#print axioms YangMills.PurityGap.sliceDot_abs_bound

