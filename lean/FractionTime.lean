import ThermalReplay
import ExchangeWilson
import Mathlib.Analysis.SpecificLimits.Basic

/-! Spectral interpolation with integer exponents and the rounding term
for a step of ratio 4/3. No assumption of exact divisibility is needed. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open MeasureTheory YangMills.PurityGap.ThermalReplay Filter
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem interpolate {P Q n m : ℕ} (hmn : n ≤ m) (hm : m*P ≤ n*Q)
    {r y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z)
    (hy : r^P ≤ y) (hu : z ≤ r^(Q-P) * y) : z^n ≤ y^m := by
  have hn : 0 ≤ y := (pow_nonneg hr _).trans hy
  have h : P*(m-n) ≤ (Q-P)*n := by
    rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_comm P m,Nat.mul_comm Q n]
    omega
  calc
    _ ≤ (r^(Q-P)*y)^n := pow_le_pow_left₀ hz hu _
    _ = r^((Q-P)*n) * y^n := by rw [mul_pow,pow_mul]
    _ ≤ r^(P*(m-n)) * y^n := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr hr' h) (by positivity)
    _ ≤ y^(m-n) * y^n := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) (by positivity)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hmn]

def next (t : ℕ) := 4*(t+2)/3 - 2

theorem next_le (t : ℕ) : t ≤ next t := by unfold next; omega

theorem round_down {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hh : u^4 < v^3) :
    ∃ N : ℕ, ∀ P Q : ℕ, N ≤ P → 4*P ≤ 3*Q+2 → ∀ y z : ℝ, 0 ≤ y → 0 ≤ z →
      y ≤ u → z^P ≤ y^Q → z ≤ v := by
  have hlt : u^4/v^3 < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hh])
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ u^4/v^3) hlt
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show 0 < u^2 by positivity)))
  refine ⟨N,fun P Q hp hq y z hy hz h h' => ?_⟩
  have ha : (u^4/v^3)^P < u^2 := hN P hp
  rw [div_pow,div_lt_iff₀ (by positivity),← pow_mul,← pow_mul] at ha
  have hw : u^2*z^(3*P) < u^2*v^(3*P) := calc
    _ ≤ u^2*u^(3*Q) := by
      rw [Nat.mul_comm 3 P,Nat.mul_comm 3 Q,pow_mul,pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (h'.trans (pow_le_pow_left₀ hy h Q)) 3) (by positivity)
    _ = u^(3*Q+2) := by rw [pow_add,mul_comm]
    _ ≤ u^(4*P) := pow_le_pow_of_le_one hu.le hu' hq
    _ < _ := ha
  by_contra! hle
  exact hw.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hle.le _) (by positivity))

variable {g : GaugeGroup}
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

def excess (L : Fin 3 → ℕ+) (t : ℕ) : ℝ := Real.exp (aX μ β hβ L t) - 1

theorem excess_nn (L : Fin 3 → ℕ+) (t : ℕ) : 0 ≤ excess μ β hβ L t :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (aX_nonneg μ β hβ L t))

theorem excess_eq (L : Fin 3 → ℕ+) (t : ℕ) [NeZero (t+2)] :
    excess μ β hβ L t = an_normalizedTrace (L := L) μ β hβ (t+2) - 1 := by
  unfold excess aX
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (an_normalizedTrace_one_le μ β hβ _ (by omega)))]

theorem powers (L : Fin 3 → ℕ+) (p q n m : ℕ) (hp : p ≤ q) (hn : n ≤ m)
    (h : m*(p+2) ≤ n*(q+2)) :
    excess μ β hβ L q ^ n ≤ excess μ β hβ L p ^ m := by
  letI : NeZero (p+2) := ⟨by omega⟩
  letI : NeZero (q+2) := ⟨by omega⟩
  let r := an_physicalLambda (L := L) μ β hβ
  have hr : 0 < r 0 := an_physicalLambda_zero_pos μ β hβ
  have hi : 0 ≤ r 1 / r 0 := div_nonneg (an_physicalLambda_nonneg μ β hβ _) hr.le
  have hj : r 1 / r 0 ≤ 1 :=
    (div_le_one hr).mpr (an_physicalLambda_antitone μ β hβ (by omega))
  have hz := excess_nn μ β hβ L q
  rw [excess_eq] at hz
  rw [excess_eq,excess_eq]
  apply interpolate hn h hi hj hz (aRatio_one_pow_le_excited μ β hβ L (p+2) (by omega))
  apply weighted_tail μ β hβ _ _ (by omega) (by omega)
  intro i
  exact div_le_div_of_nonneg_right (an_physicalLambda_antitone μ β hβ (by omega)) hr.le

#print axioms interpolate
#print axioms round_down
#print axioms powers
end YangMills.PurityGap.Fraction
