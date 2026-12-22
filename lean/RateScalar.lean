import ExchangeScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-! Quantitative recursion for a small normalized excited trace y.
The constants are chosen for a short certificate. -/
noncomputable section
namespace YangMills.PurityGap.Rate
open YangMills.PurityGap.Exchange Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000

def w (y : ℝ) : ℝ := 1 / (1+y)
def c : ℝ := 201/100

theorem half {y : ℝ} (h : 0 ≤ y) (h' : y < 1) : 1/2 < w y := by
  unfold w
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem quad (y : ℝ) (hy : 0 ≤ y) : Q (w y) = (1+y^2) / (1+y)^2 := by
  unfold Q w
  field_simp
  ring

theorem step_poly {y : ℝ} (h : 0 ≤ y) (hy : y ≤ 1/1000) :
    (1+(c*y)^2) * (1+y)^4 ≤ (1+c*y)^2 := by
  have hh : 0 ≤ 2*c - 4 - 6*y - (4+4*c^2)*y^2 - (1+6*c^2)*y^3 -
      4*c^2*y^4 - c^2*y^5 := by
    unfold c
    linarith only [hy,pow_le_pow_left₀ h hy 2,pow_le_pow_left₀ h hy 3,
      pow_le_pow_left₀ h hy 4,pow_le_pow_left₀ h hy 5]
  linarith only [mul_nonneg h hh]

theorem grow {y : ℝ} (h : 0 ≤ y) (hy : y ≤ 1/1000) :
    1/2 < w (c*y) ∧ Q (w (c*y)) ≤ (w y)^4 := by
  have h0 : 0 ≤ c*y := by unfold c; positivity
  refine ⟨half h0 (by unfold c; linarith),?_⟩
  rw [quad _ h0]
  unfold w
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact step_poly h hy

theorem square {y z : ℝ} (hy : 0 ≤ y) (hz : y^2 ≤ z) :
    w z * Q (w y) ≤ (w y)^2 := by
  have hz0 := (sq_nonneg y).trans hz
  rw [quad _ hy]
  unfold w
  rw [div_pow,one_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith only [hz]

theorem cycle {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/8191) :
    let a := w (c*y)
    let b := w (c*(c*y))
    let d := w (c*(c*(c*y)))
    let r := w (66*y^2)
    1/2 < a ∧ Q a ≤ (w y)^4 ∧ 1/2 < b ∧ Q b ≤ a^4 ∧
        1/2 < d ∧ Q d ≤ b^4 ∧ 1/2 < r ∧ r * Q d ≤ d^2 := by
  have cp : 0 < c := by unfold c; norm_num
  have ha := grow hy (by linarith)
  have hb := grow (show 0 ≤ c*y by positivity) (by unfold c; linarith)
  have hd := grow (show 0 ≤ c*(c*y) by positivity) (by unfold c; linarith)
  have hr := half (show 0 ≤ 66*y^2 by positivity)
    (by linarith only [pow_le_pow_left₀ hy hu 2])
  have hs : (c*(c*(c*y)))^2 ≤ 66*y^2 := by unfold c; linarith only [sq_nonneg y]
  exact ⟨ha.1,ha.2,hb.1,hb.2,hd.1,hd.2,hr,square (by positivity) hs⟩

theorem weight_iff {y x : ℝ} (hy : 0 ≤ y) :
    w y ≤ Real.exp (-x) ↔ Real.exp x - 1 ≤ y := by
  unfold w
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem exp64 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/8191) :
    Real.exp (64*x) - 1 ≤ 65*y := by
  have hm : 64*x < 1 := by linarith
  have h := Real.exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ 64*x) hm
  suffices hh : 1/(1-64*x) ≤ 1+65*x by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_nonneg hx (show 0 ≤ 1-4160*x by linarith)]

/-- A fixed constant in front of a decaying power can be absorbed by an
arbitrarily small change in its base on a sufficiently late tail. -/
theorem absorb {y r : ℝ} (hy : 0 ≤ y) (hr : 66*y < r) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (66*y)^n ≤ r^n/64 := by
  have hr0 : 0 < r := by linarith
  have hu : 66*y/r < 1 := (div_lt_iff₀ hr0).mpr (by linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 66*y/r) hu
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/64)))
  refine ⟨B,fun n hn => ?_⟩
  have h : (66*y/r)^n < 1/64 := hB n hn
  rw [div_pow,div_lt_iff₀ (by positivity)] at h
  linarith only [h]

#print axioms step_poly
#print axioms cycle
#print axioms weight_iff
#print axioms exp64
#print axioms absorb
end YangMills.PurityGap.Rate
