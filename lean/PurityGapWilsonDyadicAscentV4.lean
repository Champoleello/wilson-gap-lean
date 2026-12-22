import PurityGapWilsonPurityRatioV5
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace YangMills.PurityGap

/-- 06d_singlecube.tex, L126–139. The exchange identity and monotonicity of the two
directional functions are hypotheses. No Wilson box comparison is asserted by this lemma. -/
theorem elongation_from_exchange {T m₀ m zT zm₀ zm Y₀ Y L₀ L : ℝ}
    (hT : 0 ≤ T) (hTm : T < m₀) (hmm : m₀ ≤ m)
    (_hzT : 0 ≤ zT) (hz₀ : zm₀ ≤ zT) (hzm : 0 ≤ zm)
    (hY₀ : 0 ≤ Y₀) (hY : Y ≤ Y₀)
    (h₀ : L₀ = m₀ * zT - T * zm₀ + Y₀)
    (hm : L = m * zT - T * zm + Y) :
    L ≤ m / (m₀ - T) * (L₀ - Y₀) + Y₀ ∧ L ≤ m / (m₀ - T) * L₀ := by
  have hd : 0 < m₀ - T := sub_pos.mpr hTm
  have hL₀ : (m₀ - T) * zT ≤ L₀ - Y₀ := by
    have hh := mul_le_mul_of_nonneg_left hz₀ hT
    nlinarith only [h₀, hh]
  have hratio : 1 ≤ m / (m₀ - T) := (le_div_iff₀ hd).2 (by linarith)
  have hzn : zT ≤ (L₀ - Y₀) / (m₀ - T) := (le_div_iff₀ hd).2
    (by simpa only [mul_comm] using hL₀)
  have h1 : L ≤ m * zT + Y₀ := by
    linarith only [hm, hY, mul_nonneg hT hzm]
  have h2 : m * zT ≤ m / (m₀ - T) * (L₀ - Y₀) := by
    calc
      _ ≤ m * ((L₀-Y₀)/(m₀-T)) := mul_le_mul_of_nonneg_left hzn (by linarith)
      _ = _ := by ring
  exact ⟨by linarith, by nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hratio) hY₀]⟩

/-- 06d_singlecube.tex, L198–201: abstract input names indicate the independent
box elongation and spectral doubling assumptions. -/
theorem dyadic_cube_step_from_volume {X X₂ Xbig d d₂ : ℝ}
    (_hX : 0 ≤ X) (hd : 0 ≤ d)
    (hVol : Xbig ≤ 64*X)
    (hcurve : d = Real.exp Xbig - 1)
    (hDouble : d₂ ≤ d^2) (hLog : X₂ ≤ d₂) :
    X₂ ≤ (Real.exp (64*X) - 1)^2 := by
  have h0 : d ≤ Real.exp (64*X) - 1 := by rw [hcurve]; exact sub_le_sub_right (Real.exp_le_exp.mpr hVol) 1
  exact hLog.trans (hDouble.trans (pow_le_pow_left₀ hd h0 2))

private theorem ascentExpIneq {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 126) :
    Real.exp (64*v^2) - 1 ≤ (64*127/126 : ℝ)*v^2 := by
  have hx : 0 ≤ 64*v^2 := by positivity
  have hs : v^2 ≤ (1/126 : ℝ)^2 := pow_le_pow_left₀ hv hv' 2
  have hy : 64*v^2 < 1 := by nlinarith only [hs]
  have he := Real.exp_bound_div_one_sub_of_interval hx hy
  have hb : (0 : ℝ) < 1-64*v^2 := by linarith
  have hm : 1/(1-64*v^2) ≤ 1+(64*127/126 : ℝ)*v^2 := by
    apply (div_le_iff₀ hb).2
    have hc : 0 ≤ (v^2) * ((127/126 : ℝ)*(1-64*v^2)-1) :=
      mul_nonneg (sq_nonneg v) (by nlinarith only [hs])
    nlinarith only [hc]
  linarith only [he.trans hm]

/-- The arithmetic envelope in 06d_singlecube.tex, L189–206.
The recurrence is an explicit hypothesis, not a result about actual Wilson volumes. -/
theorem dyadic_arithmetic_ascent (X : ℕ → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hbase : X 0 ≤ 1/8192)
    (hstep : ∀ i, X (i+1) ≤ (Real.exp (64*X i) - 1)^2) :
    ∀ i, Real.exp (64*X i) - 1 ≤ ((32/63 : ℝ)^(2^i)) / (64*127/126) := by
  let v (i : ℕ) := Real.exp (64*X i) - 1
  let u : ℝ := 32/63
  let C : ℝ := 64*127/126
  have hC : 0 < C := by norm_num [C]
  have hu : 0 ≤ u := by norm_num [u]
  have hu1 : u ≤ 1 := by norm_num [u]
  have hv (i : ℕ) : 0 ≤ v i := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by nlinarith [hX i]))
  change ∀ i, v i ≤ u^(2^i) / C
  have hb : v 0 ≤ 1/127 := by
    have harg : 64*X 0 ≤ (1/128 : ℝ) := by linarith
    have he := Real.exp_bound_div_one_sub_of_interval
      (show 0 ≤ (1/128 : ℝ) by norm_num) (show (1/128 : ℝ) < 1 by norm_num)
    calc
      _ ≤ Real.exp (1/128 : ℝ) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr harg) 1
      _ ≤ _ := by norm_num at he ⊢; linarith
  intro i
  induction i with
  | zero => norm_num [u,C]; exact hb
  | succ i ih =>
    have huPow : u^(2^i) ≤ u := by
      conv_rhs => rw [← pow_one u]
      exact pow_le_pow_of_le_one hu hu1 (by
        have h : 0 < (2 : ℕ)^i := by positivity
        omega)
    have hvsm : v i ≤ 1/126 := by
      calc
        _ ≤ u^(2^i)/C := ih
        _ ≤ u/C := div_le_div_of_nonneg_right huPow hC.le
        _ ≤ _ := by norm_num [u,C]
    have hV : v (i+1) ≤ C * v i^2 := by
      have hh : 64*X (i+1) ≤ 64*v i^2 := by
        have h := hstep i
        change X (i+1) ≤ v i^2 at h
        linarith
      exact (sub_le_sub_right (Real.exp_le_exp.mpr hh) 1).trans (ascentExpIneq (hv i) hvsm)
    calc
      _ ≤ C*v i^2 := hV
      _ ≤ C*(u^(2^i)/C)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv i) ih 2) hC.le
      _ = _ := by
        have he : u^((2 : ℕ)^(i+1)) = (u^(2^i))^2 := by
          rw [show (2 : ℕ)^(i+1) = 2^i * 2 from pow_succ 2 i, pow_mul]
        rw [he]
        field_simp [hC.ne']

open scoped BigOperators in
/-- Fixed-box temporal doubling for the nonnegative excited spectral terms, with
summability of the two periods explicit. Those summability hypotheses can be supplied
by the compiled Wilson physical spectral trace. -/
theorem temporalExcited_doubling {a : ℕ → ℝ}
    (h0 : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hs₂ : Summable (fun i => (a i)^2)) :
    (∑' i, (a i)^2) ≤ (∑' i, a i)^2 := by
  let S := ∑' i, a i
  have hh (i : ℕ) : (a i)^2 ≤ S * a i := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum i (fun j _ => h0 j)) (h0 i)
  have he := hs₂.tsum_le_tsum hh (hs.mul_left S)
  rwa [hs.tsum_mul_left, ← pow_two] at he

theorem dyadic_band_eigen_bound (i T₀ : ℕ) {r v : ℝ} (hr : 0 ≤ r)
    (hrv : r^(2^i*T₀) ≤ v) (hv : v ≤ ((32/63 : ℝ)^(2^i))/(64*127/126)) :
    r^T₀ ≤ (32/63 : ℝ) := by
  have hp : (2 : ℕ)^i ≠ 0 := by positivity
  apply (pow_le_pow_iff_left₀ (pow_nonneg hr _) (by norm_num) hp).1
  rw [← pow_mul, Nat.mul_comm T₀]
  apply hrv.trans (hv.trans _)
  exact div_le_self (by positivity) (by norm_num)

theorem dyadic_ascent_from_comparison (X Xbig DT D2T : ℕ → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hbase : X 0 ≤ 1/8192)
    (hVol : ∀ i, Xbig i ≤ 64*X i)
    (hDT : ∀ i, 0 ≤ DT i)
    (hcurve : ∀ i, DT i = Real.exp (Xbig i) - 1)
    (hDouble : ∀ i, D2T i ≤ (DT i)^2)
    (hLog : ∀ i, X (i+1) ≤ D2T i) :
    ∀ i, Real.exp (64*X i) - 1 ≤ ((32/63 : ℝ)^(2^i))/(64*127/126) :=
  dyadic_arithmetic_ascent X hX hbase (fun i =>
    dyadic_cube_step_from_volume (hX i) (hDT i)
      (hVol i) (hcurve i) (hDouble i) (hLog i))

theorem compose_directional_elongations {x₀ x₁ x₂ x₃ f₁ f₂ f₃ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (h₁ : x₃ ≤ f₁*x₂) (h₂ : x₂ ≤ f₂*x₁) (h₃ : x₁ ≤ f₃*x₀) :
    x₃ ≤ (f₁*f₂*f₃)*x₀ := by
  calc
    _ ≤ f₁*x₂ := h₁
    _ ≤ f₁*(f₂*x₁) := mul_le_mul_of_nonneg_left h₂ hf₁
    _ ≤ f₁*(f₂*(f₃*x₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hf₂) hf₁
    _ = _ := by ring

open MeasureTheory in
/-- Actual fixed spatial box, same β. No spatial enlargement premise. -/
theorem wilsonNormalizedTrace_excitedDoubling {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (β : ℝ) (hβ : 0 ≤ β) (P : ℕ) [NeZero P] [NeZero (2*P)] (hP : 2 ≤ P) :
    wilsonNormalizedTrace (L := L) haar β hβ (2*P) - 1 ≤
      (wilsonNormalizedTrace (L := L) haar β hβ P - 1)^2 := by
  let r := physicalLambda (L := L) haar β hβ
  let a := fun i : ℕ => (r (i+1) / r 0)^P
  have hr0 : 0 < r 0 := physicalLambda_zero_pos haar β hβ
  have hs (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
      Summable (fun i => (r i / r 0)^M) := by
    simp_rw [div_pow, div_eq_mul_inv]
    exact (realPhysicalPowerSum (L := L) haar β hβ M hM).1.mul_right _
  have ht : Summable a := (hs P hP).comp_injective (fun _ _ h => Nat.succ.inj h)
  have he (i : ℕ) : (r (i+1)/r 0)^(2*P) = (a i)^2 := by
    unfold a
    rw [show 2*P = P*2 by omega, pow_mul]
  have ht₂ : Summable (fun i => (r (i+1)/r 0)^(2*P)) :=
    (hs (2*P) (by omega)).comp_injective (fun _ _ h => Nat.succ.inj h)
  have hta : Summable (fun i => (a i)^2) := by simpa only [he] using ht₂
  have h0 (i : ℕ) : 0 ≤ a i :=
    pow_nonneg (div_nonneg (physicalLambda_nonneg haar β hβ _) hr0.le) _
  have hhead (M : ℕ) : (r 0 / r 0)^M = 1 := by rw [div_self hr0.ne', one_pow]
  have hp1 : wilsonNormalizedTrace (L := L) haar β hβ P - 1 = ∑' i, a i := by
    rw [wilsonNormalizedTrace_eq haar β hβ P hP]
    have hsplit : (∑' i, (r i / r 0)^P) = (r 0 / r 0)^P + ∑' i, a i :=
      tsum_eq_zero_add' (f := fun i => (r i / r 0)^P) ht
    rw [hsplit, hhead]
    ring
  have hp2 : wilsonNormalizedTrace (L := L) haar β hβ (2*P) - 1 = ∑' i, (a i)^2 := by
    rw [wilsonNormalizedTrace_eq haar β hβ (2*P) (by omega)]
    have hsplit : (∑' i, (r i / r 0)^(2*P)) =
        (r 0 / r 0)^(2*P) + ∑' i, (r (i+1) / r 0)^(2*P) :=
      tsum_eq_zero_add' (f := fun i => (r i / r 0)^(2*P)) ht₂
    rw [hsplit, hhead]
    simp_rw [he]
    ring
  rw [hp1, hp2]
  exact temporalExcited_doubling h0 ht hta

end YangMills.PurityGap
#print axioms YangMills.PurityGap.elongation_from_exchange
#print axioms YangMills.PurityGap.dyadic_cube_step_from_volume
#print axioms YangMills.PurityGap.dyadic_arithmetic_ascent
#print axioms YangMills.PurityGap.temporalExcited_doubling
#print axioms YangMills.PurityGap.dyadic_band_eigen_bound

#print axioms YangMills.PurityGap.dyadic_ascent_from_comparison
#print axioms YangMills.PurityGap.compose_directional_elongations

#print axioms YangMills.PurityGap.wilsonNormalizedTrace_excitedDoubling

