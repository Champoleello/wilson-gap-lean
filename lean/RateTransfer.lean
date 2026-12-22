import RateScalar
import ExchangeWilson
import ThermalReplay

/-! A sharper decay rate on sufficiently large volumes. The spatial cube
is kept fixed in each spectral comparison. Adapted from the finite transfer
argument in ThermalReplay with a new iteration and a late-volume threshold. -/
noncomputable section
namespace YangMills.PurityGap.Rate
open MeasureTheory YangMills.PurityGap.Exchange YangMills.PurityGap.ThermalReplay
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
variable {g : GaugeGroup}
section
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

def tail (t : ℕ) : ℝ := Real.exp (aCubeX μ β hβ t) - 1

theorem tail_nonneg (t : ℕ) : 0 ≤ tail μ β hβ t :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (aX_nonneg μ β hβ _ _))

theorem recursion (t : ℕ) {y : ℝ}
    (ht : tail μ β hβ t ≤ y) (hu : y ≤ 1/8191) :
    tail μ β hβ (aDouble t) ≤ 66*y^2 := by
  have hy := (tail_nonneg μ β hβ t).trans ht
  have hh : w y ≤ weight μ β hβ (aCube (aDouble t)) t := (weight_iff hy).mpr ht
  have he := cube_step μ β hβ t (half hy (by linarith)) hh (cycle hy hu)
  exact (weight_iff (by positivity : 0 ≤ 66*y^2)).mp he

theorem envelope (t : ℕ) {y : ℝ}
    (ht : tail μ β hβ t ≤ y) (hu : y ≤ 1/8191) (j : ℕ) :
    tail μ β hβ (aDouble^[j] t) ≤ y ∧
    66 * tail μ β hβ (aDouble^[j] t) ≤ (66*y)^(2^j) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,pow_one]
    exact ⟨ht,by linarith⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul]
    have hn := tail_nonneg μ β hβ (aDouble^[j] t)
    have h := recursion μ β hβ _ le_rfl (ih.1.trans hu)
    constructor
    · have hsmall : 0 ≤ 1 - 66 * tail μ β hβ (aDouble^[j] t) := by linarith only [hu,ih.1]
      exact h.trans (by linarith only [ih.1, mul_nonneg hn hsmall])
    · linarith only [h, pow_le_pow_left₀ (mul_nonneg (by norm_num) hn) ih.2 2]

/-- At one intermediate time D the trace bound controls the entire
spectrum. At time M ≥ 2D the factor 1/64 has been squared. -/
theorem finish (L : Fin 3 → ℕ+) (D M : ℕ) [NeZero D] [NeZero M]
    (hd : 2 ≤ D) (hm : 2*D ≤ M) {b : ℝ} (hb : 0 < b)
    (ht : an_normalizedTrace (L := L) μ β hβ D - 1 ≤ b^D/64) :
    an_normalizedTrace (L := L) μ β hβ M - 1 ≤ b^M/4096 := by
  letI : NeZero (2*D) := ⟨by omega⟩
  let r := an_physicalLambda (L := L) μ β hβ
  have hp : 0 < r 0 := an_physicalLambda_zero_pos μ β hβ
  have hratio (i : ℕ) : r (i+1) / r 0 ≤ b := by
    have h0 : 0 ≤ r (i+1) / r 0 :=
      div_nonneg (an_physicalLambda_nonneg μ β hβ _) hp.le
    have h1 : r (i+1) / r 0 ≤ r 1 / r 0 :=
      div_le_div_of_nonneg_right (an_physicalLambda_antitone μ β hβ (by omega)) hp.le
    have hpow : (r (i+1) / r 0)^D ≤ b^D := (pow_le_pow_left₀ h0 h1 D).trans
      ((aRatio_one_pow_le_excited μ β hβ L D hd).trans
        (ht.trans (div_le_self (by positivity) (by norm_num))))
    by_contra! h
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ h hb.le (by omega))
  have hd0 := sub_nonneg.mpr (an_normalizedTrace_one_le (L := L) μ β hβ D hd)
  have he : an_normalizedTrace (L := L) μ β hβ (2*D) - 1 ≤ b^(2*D)/4096 := by
    refine (an_normalizedTrace_excitedDoubling (L := L) μ β hβ D hd).trans ?_
    apply (pow_le_pow_left₀ hd0 ht 2).trans
    rw [Nat.mul_comm 2 D, pow_mul]
    exact le_of_eq (by ring)
  apply (weighted_tail μ β hβ _ _ (by omega) hm b hratio).trans
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hb.le _)).trans
  rw [← mul_div_assoc,← pow_add,Nat.sub_add_cancel hm]

/-- The factor 4(B+1) affects only the volume from which the estimate
holds. It has no effect on the decay exponent. -/
theorem late_decay (t n : ℕ) {y K : ℝ} {B : ℕ}
    (hK : 1 < K) (hbase : tail μ β hβ t ≤ y) (hu : y ≤ 1/8191)
    (habs : ∀ a : ℕ, B ≤ a → (66*y)^a ≤ (1/K)^a/64)
    (hlo : (4*(B+1))*(aLength t).val ≤ (aLength n).val) :
    let M := (aLength n).val
    let T := (aLength t).val
    letI : NeZero M := ⟨(aLength n).ne_zero⟩
    an_normalizedTrace (L := aCube n) μ β hβ M - 1 ≤
       Real.exp (-(Real.log K)/(T:ℝ) * (M:ℝ)) / 4096 := by
  let M := (aLength n).val
  let T := (aLength t).val
  letI : NeZero M := ⟨(aLength n).ne_zero⟩
  have hT : 0 < T := (aLength t).pos
  have hm : 2*T ≤ M := (Nat.mul_le_mul_right T (by omega : 2 ≤ 4*(B+1))).trans hlo
  obtain ⟨j,hj,hj'⟩ := exists_nat_dyadic_box T M hT hm
  have hjB : B ≤ 2^j := by
    by_contra! h
    have hh : 4*(2^j*T) ≤ 4*(B+1)*T := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right T (by omega)
    exact (not_lt_of_ge (hh.trans hlo)) hj'
  let s := aDouble^[j] t
  let D := (aLength s).val
  have he : D = 2^j * T := aLength_iterate t j
  have hd2 : 2 ≤ D := by unfold D aLength; dsimp; omega
  have hDM : 2*D ≤ M := by rw [he]; exact hj
  letI : NeZero D := ⟨by omega⟩
  have hx := aCube_X_le_64 μ β hβ s n (by change 2*D ≤ M; exact hDM)
      (by change M < 4*D; rw [he]; exact hj')
  have henv := envelope μ β hβ t hbase hu j
  let d := -(Real.log K)/(T:ℝ)
  let b := Real.exp d
  have hbD : b^D = (1/K)^(2^j) := by
    have hn : (T:ℝ) ≠ 0 := by positivity
    have hBT : b^T = 1/K := by
      unfold b d
      rw [← Real.exp_nat_mul,show (T:ℝ) * (-(Real.log K)/(T:ℝ)) =
        -(Real.log K) by field_simp, Real.exp_neg, Real.exp_log (by linarith), one_div]
    rw [he, Nat.mul_comm, pow_mul, hBT]
  have hD : an_normalizedTrace (L := aCube n) μ β hβ D - 1 ≤ b^D / 64 := by
    have ex : Real.exp (aX μ β hβ (aCube n) s) =
        an_normalizedTrace (L := aCube n) μ β hβ D := by
      change Real.exp (Real.log (an_normalizedTrace (L := aCube n) μ β hβ D)) = _
      exact Real.exp_log (zero_lt_one.trans_le (an_normalizedTrace_one_le μ β hβ D hd2))
    rw [hbD, ← ex]
    apply (sub_le_sub_right (Real.exp_le_exp.mpr hx) 1).trans
    have h0 : 0 ≤ aCubeX μ β hβ s := aX_nonneg μ β hβ _ _
    have hl : aCubeX μ β hβ s ≤ tail μ β hβ s := by
      unfold tail
      linarith only [Real.add_one_le_exp (aCubeX μ β hβ s)]
    apply (exp64 h0 hl (henv.1.trans hu)).trans
    exact (mul_le_mul_of_nonneg_right (by norm_num : (65:ℝ) ≤ 66)
      (tail_nonneg μ β hβ s)).trans (henv.2.trans (habs _ hjB))
  apply (finish μ β hβ _ _ _ hd2 hDM (Real.exp_pos d) hD).trans
  rw [← Real.exp_nat_mul,mul_comm (M:ℝ)]

end

#print axioms recursion
#print axioms envelope
#print axioms finish
#print axioms late_decay
end YangMills.PurityGap.Rate
