import CenterBox
import CenterTrace
import ScheduleBudget
import WilsonBridge

/-! No bounded integer witness survives refinement on these Wilson families.
All β thresholds below may depend on the fixed lattice lengths. No positive
lower bound on the physical length follows from this argument. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory YangMills.PurityGap.Exchange Filter
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

section
variable (μ : Measure g.image) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
variable (ρ : g.image →* Mat) (z : g.image) (hz : ρ z = -1) (hc : ∀ a, Commute z a)

include hz hc in
/-- At fixed spatial and temporal sizes ≥ 2 the liminf of X is at least log 2.
In particular, no upper bound strictly below log 2 can hold cofinally. -/
theorem fixed_X (l t : ℕ) {s : ℝ} (hs : s < Real.log 2) :
    letI : μ.IsMulRightInvariant := publicHaar_rightInvariant g μ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β : ℝ, B ≤ β → ∀ hb : 0 ≤ β,
      s < aX μ β hb (aCube l) t := by
  letI : μ.IsMulRightInvariant := publicHaar_rightInvariant g μ
  let r := Real.exp s - 1
  have hr : r < 1 := by
    have hu := Real.exp_lt_exp.mpr hs
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hu
    unfold r
    linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/16) hr
  let u := aDouble^[j] t
  obtain ⟨B,hB,h⟩ := fixed_box μ ρ z hz hc (aLength l).val (aLength u).val
  refine ⟨B,hB,fun β hβ hb => ?_⟩
  by_contra! hsmall
  have hy : Real.exp (aX μ β hb (aCube l) t) - 1 ≤ r :=
    sub_le_sub_right (Real.exp_le_exp.mpr hsmall) _
  have hn := (decay μ β hb (aCube l) t hr.le hy j).2.trans hj.le
  have hn' := (aX_antitone μ β hb (aCube l) (show u ≤ aDouble u by unfold aDouble; omega))
  have hm := (sub_le_sub_right (Real.exp_le_exp.mpr hn') 1).trans hn
  exact (h β hβ).not_ge (near_pure μ β hb l (aDouble u) (2*(aLength u).val)
    (aLength_double u).symm hm)

include hz hc in
theorem fixed_defect (P : ℕ) [NeZero P] (hP : 2 ≤ P)
    {s : ℝ} (hs : s < Real.log 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B, s <
      2 * Real.log (rectangularWilsonPartition g (2*P) P β μ) -
        Real.log (rectangularWilsonPartition g (2*P) (2*P) β μ) := by
  letI : μ.IsMulRightInvariant := publicHaar_rightInvariant g μ
  obtain ⟨t,rfl⟩ : ∃ t, P = t+2 := ⟨P-2, by omega⟩
  obtain ⟨B,hB,h⟩ := fixed_X μ ρ z hz hc (aDouble t) t hs
  refine ⟨B,hB,fun β hb => ?_⟩
  have hβ := hB.trans hb
  rw [← defect_eq_log μ β hβ t]
  unfold defect
  have hu := aX_antitone μ β hβ (aCube (aDouble t))
    (show t ≤ aDouble t by unfold aDouble; omega)
  linarith only [hu,h β hb hβ]
end

/-- Uniform in the outer index p. The lower bound on k depends on N and s. -/
theorem escape (C : YM.Family g.core) (hG : g.core.Simple) (H : C.Makes)
    (ρ : g.image →* Mat) (z : g.image) (hz : ρ z = -1) (hc : ∀ a, Commute z a)
    {s : ℝ} (hs : s < Real.log 2) (N : ℕ) :
    ∃ k₀, ∀ k ≥ k₀, ∀ p P : ℕ, 2 ≤ P →
      SeedAt (wilsonFamily (g := g) C) k p P s → N < P := by
  let W := wilsonFamily (g := g) C
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ h _ => by omega⟩
  | succ N ih =>
    obtain ⟨j,hj⟩ := ih
    by_cases h : 2 ≤ N+1
    · obtain ⟨B,_,hB⟩ := fixed_defect W.haar ρ z hz hc (N+1) h hs
      obtain ⟨l,hl⟩ := ScheduleBudget.beyond C hG H B
      refine ⟨max j l,fun k hk p P hP hh => ?_⟩
      have ht := hj k (le_trans (le_max_left _ _) hk) p P hP hh
      by_contra! he
      obtain rfl : P = N+1 := by omega
      obtain ⟨_,_,hu⟩ := hh
      exact (hB (C.beta k p) (hl k (le_trans (le_max_right _ _) hk) p).le).not_ge hu
    · exact ⟨0,fun _ _ _ _ hp _ => by omega⟩

theorem log_lower : (1:ℝ)/2 < Real.log 2 := by
  have h := Real.add_one_lt_exp (show -(1:ℝ)/2 ≠ 0 by norm_num)
  rw [neg_div,Real.exp_neg] at h
  have he : Real.exp (1/2) < 2 := by
    by_contra! he
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he
    rw [one_div (Real.exp _)] at hi
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mpr he

#print axioms fixed_X
#print axioms fixed_defect
#print axioms escape
#print axioms log_lower
end YangMills.PurityGap.Center
