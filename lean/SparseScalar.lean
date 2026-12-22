import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

set_option autoImplicit false
noncomputable section

namespace YMAudit.SparseScalar
open Filter Set MeasureTheory
open scoped Topology

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

def moment (μ : Measure UnitInterval) (n : ℕ) : ℝ :=
  ∫ u, u.val ^ n ∂μ

def stencil (q : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  q * g n - (1+q) * g (n+1) + g (n+2)

def density (q : ℝ) (n : ℕ) (u : UnitInterval) : ℝ :=
  u.val^n * (1-u.val) * (q-u.val)

def interval (r s : ℝ) : Set UnitInterval :=
  {u | r ≤ u.val ∧ u.val ≤ s}

def openBand (q : ℝ) : Set UnitInterval :=
  {u | q < u.val ∧ u.val < 1}

def deficit (μ : Measure UnitInterval) (q : ℝ) (n : ℕ) : ℝ :=
  max 0 (-stencil q (moment μ) n)

private lemma integrable_cont (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {f : UnitInterval → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_pow (μ : Measure UnitInterval) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun u : UnitInterval => u.val^n) μ :=
  integrable_cont μ (continuous_subtype_val.pow n)

private lemma integrable_density (μ : Measure UnitInterval) [IsFiniteMeasure μ] (q : ℝ) (n : ℕ) :
    Integrable (density q n) μ :=
  integrable_cont μ (((continuous_subtype_val.pow n).mul
    (continuous_const.sub continuous_subtype_val)).mul (continuous_const.sub continuous_subtype_val))

theorem stencil_integral (μ : Measure UnitInterval) [IsFiniteMeasure μ] (q : ℝ) (n : ℕ) :
    stencil q (moment μ) n = ∫ u, density q n u ∂μ := by
  unfold stencil moment
  have hi (a : ℝ) (k : ℕ) : Integrable (fun u : UnitInterval => a*u.val^k) μ :=
    (integrable_pow μ k).const_mul a
  have hd : Integrable (fun u : UnitInterval => q*u.val^n - (1+q)*u.val^(n+1)) μ :=
    (hi _ _).sub (hi _ _)
  calc
    _ = (∫ u : UnitInterval, q*u.val^n - (1+q)*u.val^(n+1) + u.val^(n+2) ∂μ) := by
      rw [integral_add hd (integrable_pow μ _), integral_sub (hi _ _) (hi _ _),
        integral_const_mul, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ ?_)
      intro u
      unfold density
      rw [show n+2 = (n+1)+1 by omega, pow_succ _ (n+1), pow_succ _ n]
      ring

theorem density_nonneg_of_le {q : ℝ} (n : ℕ) (u : UnitInterval) (hu : u.val ≤ q) :
    0 ≤ density q n u := by
  exact mul_nonneg (mul_nonneg (pow_nonneg u.property.1 _) (sub_nonneg.mpr u.property.2))
    (sub_nonneg.mpr hu)

theorem density_le_low {q : ℝ} (hq : q ≤ 1) (n : ℕ) (u : UnitInterval) (hu : u.val ≤ q) :
    density q n u ≤ q^n := by
  have ha : 0 ≤ 1-u.val := sub_nonneg.mpr u.property.2
  have hb : 0 ≤ q-u.val := sub_nonneg.mpr hu
  have h1 : 1-u.val ≤ 1 := by linarith [u.property.1]
  have h2 : q-u.val ≤ 1 := by linarith [u.property.1]
  unfold density
  calc
    u.val^n * (1-u.val) * (q-u.val) ≤ u.val^n * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 n)) h2 hb
        (mul_nonneg (pow_nonneg u.property.1 n) zero_le_one)
    _ = u.val^n := by simp
    _ ≤ q^n := pow_le_pow_left₀ u.property.1 hu _

theorem negative_density_lower {q r s : ℝ} (hq : 0 ≤ q) (hr : q < r) (hs : s < 1)
    (n : ℕ) (u : UnitInterval) (hu : u ∈ interval r s) :
    r^n * (1-s) * (r-q) ≤ -density q n u := by
  have hp : 0 ≤ r := hq.trans hr.le
  have hv : r ≤ u.val := hu.1
  have hw : u.val ≤ s := hu.2
  have h1 : 0 ≤ 1-s := (sub_pos.mpr hs).le
  have h2 : 0 ≤ r-q := (sub_pos.mpr hr).le
  have h3 : 1-s ≤ 1-u.val := by linarith
  have h4 : r-q ≤ u.val-q := by linarith
  calc
    r^n * (1-s) * (r-q) ≤ u.val^n * (1-u.val) * (u.val-q) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hp hv n) h3 h1 (pow_nonneg u.property.1 n))
        h4 h2 (mul_nonneg (pow_nonneg u.property.1 n) (sub_nonneg.mpr u.property.2))
    _ = -density q n u := by unfold density; ring

private lemma interval_measurable (r s : ℝ) : MeasurableSet (interval r s) :=
  (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
    (measurableSet_le continuous_subtype_val.measurable measurable_const)

theorem stencil_upper (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q r s : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : q < r) (hs : s < 1) (n : ℕ) :
    stencil q (moment μ) n ≤ μ.real univ * q^n -
      ((1-s)*(r-q)* μ.real (interval r s)) * r^n := by
  let c := r^n * (1-s) * (r-q)
  let B := interval r s
  have hB : MeasurableSet B := interval_measurable _ _
  have hI : Integrable (B.indicator (fun _ => c)) μ := (integrable_const c).indicator hB
  have hpoint (u : UnitInterval) : density q n u ≤ q^n - B.indicator (fun _ => c) u := by
    by_cases h : u ∈ B
    · rw [indicator_of_mem h]
      have hN := negative_density_lower hq hr hs n u h
      have hQ : 0 ≤ q^n := pow_nonneg hq n
      change c ≤ -density q n u at hN
      linarith
    · rw [indicator_of_notMem h, sub_zero]
      by_cases hl : u.val ≤ q
      · exact density_le_low hq1 n u hl
      · have hQ : q-u.val ≤ 0 := sub_nonpos.mpr (le_of_not_ge hl)
        exact (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg u.property.1 n) (sub_nonneg.mpr u.property.2)) hQ).trans
          (pow_nonneg hq n)
  rw [stencil_integral]
  calc
    _ ≤ ∫ u : UnitInterval, q^n - B.indicator (fun _ => c) u ∂μ :=
      integral_mono (integrable_density μ q n) ((integrable_const _).sub hI) hpoint
    _ = _ := by
      rw [integral_sub (integrable_const _) hI, integral_const, integral_indicator hB,
        setIntegral_const, smul_eq_mul, smul_eq_mul]
      dsimp [c,B]
      ring

/-- A fixed positive closed subinterval of the open band forces a
geometric deficit dominating every base strictly between q and r. -/
theorem eventually_deficit_gt_pow (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q r s t : ℝ} (hq : 0 ≤ q) (hqt : q < t) (htr : t < r) (hrs : r ≤ s)
    (hs : s < 1) (hm : μ (interval r s) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, t^n < deficit μ q n := by
  let A := μ.real univ
  let B := (1-s)*(r-q)* μ.real (interval r s)
  have hr : q < r := hqt.trans htr
  have ht0 : 0 ≤ t := hq.trans hqt.le
  have hr0 : 0 < r := hq.trans_lt hr
  have hm' : 0 < μ.real (interval r s) :=
    lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm (fun h => hm ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h)))
  have hB : 0 < B := mul_pos (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hr)) hm'
  have hqT : Tendsto (fun n : ℕ => (q/r)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq hr0.le) ((div_lt_one hr0).mpr hr)
  have htT : Tendsto (fun n : ℕ => (t/r)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ht0 hr0.le) ((div_lt_one hr0).mpr htr)
  have hT : Tendsto (fun n : ℕ => A*(q/r)^n+(t/r)^n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hqT.const_mul A).add htT
  filter_upwards [hT.eventually (gt_mem_nhds hB)] with n hn
  change A*(q/r)^n+(t/r)^n < B at hn
  have hn' : A*q^n + t^n < B*r^n := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← add_div,
      div_lt_iff₀ (pow_pos hr0 n)] at hn
    exact hn
  have hu := stencil_upper μ hq (hr.le.trans (hrs.trans hs.le)) hr hs n
  change stencil q (moment μ) n ≤ A*q^n - B*r^n at hu
  exact (show t^n < -stencil q (moment μ) n by linarith).trans_le (le_max_right ..)

private lemma exists_pos_interval (μ : Measure UnitInterval) {q : ℝ}
    (h : μ (openBand q) ≠ 0) :
    ∃ r s : ℝ, q < r ∧ r ≤ s ∧ s < 1 ∧ μ (interval r s) ≠ 0 := by
  classical
  by_contra! h'
  let I := {p : ℚ × ℚ // q < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) < 1}
  have sub : openBand q ⊆ ⋃ p : I, interval p.val.1 p.val.2 := by
    intro u hu
    obtain ⟨r, hr, hru⟩ := exists_rat_btwn hu.1
    obtain ⟨s, hus, hs⟩ := exists_rat_btwn hu.2
    exact mem_iUnion.mpr ⟨⟨(r,s),hr,hru.le.trans hus.le,hs⟩,hru.le,hus.le⟩
  exact h (measure_mono_null sub (measure_iUnion_null fun p : I =>
    h' _ _ p.property.1 p.property.2.1 p.property.2.2))

theorem stencil_nonneg_of_zero_band (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (h : μ (openBand q) = 0) (n : ℕ) :
    0 ≤ stencil q (moment μ) n := by
  have hae : ∀ᵐ u ∂μ, u ∉ openBand q := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using h
  rw [stencil_integral]
  apply integral_nonneg_of_ae
  filter_upwards [hae] with u hu
  by_cases he : u.val = 1
  · simp [density,he]
  have hle : u.val ≤ q :=
    le_of_not_gt fun hlt => hu ⟨hlt,lt_of_le_of_ne u.property.2 he⟩
  exact density_nonneg_of_le n u hle

private lemma deficit_zero_of_band (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (h : μ (openBand q) = 0) (n : ℕ) : deficit μ q n = 0 :=
  max_eq_left (neg_nonpos.mpr (stencil_nonneg_of_zero_band μ h n))

/-- Equivalent, root-free form of (D), convenient for actual sparse certificates. -/
theorem zero_band_iff_frequently_deficit_le (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) :
    μ (openBand q) = 0 ↔
      ∀ t : ℝ, q < t → ∃ᶠ n : ℕ in atTop, deficit μ q n ≤ t^n := by
  constructor
  · intro h t ht
    exact (Eventually.of_forall fun n => by
      rw [deficit_zero_of_band μ h n]
      exact pow_nonneg (hq.trans ht.le) n).frequently
  · intro h
    by_contra hn
    obtain ⟨r,s,hr,hrs,hs,hm⟩ := exists_pos_interval μ hn
    obtain ⟨t, hqt, htr⟩ := exists_between hr
    obtain ⟨n, hn₁, hn₂⟩ := ((h t hqt).and_eventually
      (eventually_deficit_gt_pow μ hq hqt htr hrs hs hm)).exists
    exact hn₂.not_ge hn₁

theorem zero_band_of_frequent_sign (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) (h : ∃ᶠ n : ℕ in atTop, 0 ≤ stencil q (moment μ) n) :
    μ (openBand q) = 0 :=
  (zero_band_iff_frequently_deficit_le μ hq).mpr fun t ht => h.mono fun n hn => by
    rw [deficit, max_eq_left (neg_nonpos.mpr hn)]
    exact pow_nonneg (hq.trans ht.le) _

private lemma deficit_le_mass (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : deficit μ q n ≤ μ.real univ := by
  apply max_le ENNReal.toReal_nonneg
  rw [stencil_integral, ← integral_neg]
  change (∫ u : UnitInterval, -density q n u ∂μ) ≤ μ.real univ
  have hi : ∫ u : UnitInterval, -density q n u ∂μ ≤ ∫ _ : UnitInterval, (1:ℝ) ∂μ := by
    apply integral_mono (integrable_density μ q n).neg (integrable_const _)
    intro u
    change -density q n u ≤ (1:ℝ)
    by_cases h : u.val ≤ q
    · exact (neg_nonpos.mpr (density_nonneg_of_le n u h)).trans zero_le_one
    · have hp : u.val ^ n ≤ 1 := by
        simpa using pow_le_pow_left₀ u.property.1 u.property.2 n
      have ha : 0 ≤ 1-u.val := sub_nonneg.mpr u.property.2
      have hb : 0 ≤ u.val-q := sub_nonneg.mpr (le_of_not_ge h)
      have h1 : 1-u.val ≤ 1 := by linarith [u.property.1]
      have h2 : u.val-q ≤ 1 := by linarith [u.property.2]
      have hh := mul_le_mul (mul_le_mul hp h1 ha zero_le_one) h2 hb
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) zero_le_one)
      have hn : -density q n u = u.val^n * (1-u.val) * (u.val-q) := by
        unfold density
        ring
      rw [hn]
      simpa using hh
  simpa only [integral_const, smul_eq_mul, mul_one] using hi

def rootDeficit (μ : Measure UnitInterval) (q : ℝ) (n : ℕ) : ℝ :=
  (deficit μ q n) ^ ((n : ℝ)⁻¹)

private lemma root_le_iff (μ : Measure UnitInterval) (q t : ℝ) (n : ℕ)
    (ht : 0 ≤ t) (hn : 0 < n) :
    rootDeficit μ q n ≤ t ↔ deficit μ q n ≤ t^n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ deficit μ q n := le_max_left .. 
  unfold rootDeficit
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hd _) ht hnR,
    ← Real.rpow_mul hd, inv_mul_cancel₀ hnR.ne',
    Real.rpow_one, Real.rpow_natCast]

/-- Exact sharp liminf form of (D), on the open band only. -/
theorem zero_band_iff_liminf_root_deficit_le (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) :
    μ (openBand q) = 0 ↔ Filter.liminf (rootDeficit μ q) atTop ≤ q := by
  have lo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (rootDeficit μ q) :=
    isBoundedUnder_of ⟨0, fun n => Real.rpow_nonneg (le_max_left ..) _⟩
  let M := max 1 (μ.real univ)
  have hM : 1 ≤ M := le_max_left ..
  have hi : ∀ᶠ n : ℕ in atTop, rootDeficit μ q n ≤ M := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (root_le_iff μ q M n (zero_le_one.trans hM) hn).mpr
      ((deficit_le_mass μ hq n).trans ((le_max_right ..).trans (le_self_pow₀ hM hn.ne')))
  have co : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) (rootDeficit μ q) :=
    IsCoboundedUnder.of_frequently_le hi.frequently
  rw [liminf_le_iff' co lo]
  rw [zero_band_iff_frequently_deficit_le μ hq]
  constructor <;> intro H t ht
  · exact ((H t ht).and_eventually (eventually_gt_atTop 0)).mono
      (fun n h => (root_le_iff μ q t n (hq.trans ht.le) h.2).mpr h.1)
  · exact ((H t ht).and_eventually (eventually_gt_atTop 0)).mono
      (fun n h => (root_le_iff μ q t n (hq.trans ht.le) h.2).mp h.1)

/-- Direct consumer for errors measured only along a cofinal subsequence. -/
theorem zero_band_of_sparse_error (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {b : ℕ → ℝ} (hb : ∀ᶠ j : ℕ in atTop, deficit μ q (k j) ≤ b j)
    (rate : ∀ t : ℝ, q < t → ∀ᶠ j : ℕ in atTop, b j ≤ t^(k j)) :
    μ (openBand q) = 0 := by
  apply (zero_band_iff_frequently_deficit_le μ hq).mpr
  intro t ht
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j, hj, hj'⟩ := ((hk.eventually (eventually_ge_atTop N)).and
    (hb.and (rate t ht))).exists
  exact ⟨k j, hj, hj'.1.trans hj'.2⟩

#print axioms zero_band_of_sparse_error

#print axioms zero_band_iff_liminf_root_deficit_le

#print axioms eventually_deficit_gt_pow
#print axioms zero_band_iff_frequently_deficit_le
#print axioms zero_band_of_frequent_sign

#print axioms stencil_integral
#print axioms density_nonneg_of_le
#print axioms negative_density_lower
#print axioms stencil_upper
end YMAudit.SparseScalar
