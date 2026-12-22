import FractionChain
import FractionDirection
import ExchangeThreshold

/-! A finite sequence of fractional steps has one integer lower cutoff N.
This N is independent of the group, the coupling and both family indices.
The time cost is bounded by the unrounded geometric progression. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem length_bound (t n : ℕ) :
    aLengthR (next^[n] t) ≤ (4/3:ℝ)^n * aLengthR t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hn (p : ℕ) : aLengthR (next p) ≤ 4/3 * aLengthR p := by
      have h : 3*aLengthR (next p) ≤ 4*aLengthR p := by
        unfold aLengthR aLength
        exact_mod_cast (show 3*(next p+2) ≤ 4*(p+2) by unfold next; omega)
      linarith
    exact (hn _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem length_ge (t n : ℕ) : t ≤ next^[n] t := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (next_le _)

section
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

theorem spatial (t : ℕ) {v a b c : ℝ}
    (hv : excess μ β hβ (aCube (aDouble t)) (next t) ≤ v)
    (ha : Accept v a) (hb : Accept (a^2) b) (hc : Accept (b^2) c) :
    excess μ β hβ (aCube (aDouble (next t))) (next t) ≤ c^2 := by
  let d := aDouble t
  let e := aDouble (next t)
  let L₀ := aCube d
  let L₁ : Fin 3 → ℕ+ := ![aLength e, aLength d, aLength d]
  let L₂ : Fin 3 → ℕ+ := ![aLength e, aLength e, aLength d]
  let L₃ := aCube e
  have e00 : aStretch L₀ 0 d = L₀ := by
    funext j; fin_cases j <;> simp [aStretch,L₀,aCube,Function.update]
  have e01 : aStretch L₀ 0 e = L₁ := by
    funext j; fin_cases j <;> simp [aStretch,L₀,L₁,aCube,Function.update]
  have e11 : aStretch L₁ 1 d = L₁ := by
    funext j; fin_cases j <;> simp [aStretch,L₁,Function.update]
  have e12 : aStretch L₁ 1 e = L₂ := by
    funext j; fin_cases j <;> simp [aStretch,L₁,L₂,Function.update]
  have e22 : aStretch L₂ 2 d = L₂ := by
    funext j; fin_cases j <;> simp [aStretch,L₂,Function.update]
  have e23 : aStretch L₂ 2 e = L₃ := by
    funext j; fin_cases j <;> simp [aStretch,L₂,L₃,aCube,Function.update]
  have h₁ : excess μ β hβ L₁ (next t) ≤ a^2 := by
    rw [← e01]
    apply directional μ β hβ L₀ 0 t _ ha
    rw [e00]; exact hv
  have h₂ : excess μ β hβ L₂ (next t) ≤ b^2 := by
    rw [← e12]
    apply directional μ β hβ L₁ 1 t _ hb
    rw [e11]; exact h₁
  change excess μ β hβ L₃ (next t) ≤ _
  rw [← e23]
  apply directional μ β hβ L₂ 2 t _ hc
  rw [e22]; exact h₂
end

theorem finite_step {u v a b c : ℝ} (h : Advance u v a b c) :
    ∃ N : ℕ, ∀ {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
      [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β) (t : ℕ), N ≤ t+2 →
      excess μ β hβ (aCube (aDouble t)) t ≤ u →
      excess μ β hβ (aCube (aDouble (next t))) (next t) ≤ c^2 := by
  obtain ⟨hu,hu',hv,ht,ha,hb,hc⟩ := h
  obtain ⟨N,hN⟩ := round_down hu hu' hv ht
  refine ⟨N,?_⟩
  intro g μ _ _ _ β hβ t hn hy
  apply spatial μ β hβ t _ ha hb hc
  have hn' : t+2 ≤ next t+2 := Nat.add_le_add_right (next_le t) 2
  exact hN (t+2) (next t+2) hn (by unfold next; omega) _ _
    (excess_nn μ β hβ _ _) (excess_nn μ β hβ _ _) hy
    (powers μ β hβ _ t (next t) (t+2) (next t+2) (next_le t) hn' (Nat.mul_comm _ _).le)

theorem bound {s u : ℝ} {n : ℕ} (h : Chain s n u) :
    ∃ N : ℕ, ∀ {g : GaugeGroup} (μ : Measure g.image) [IsProbabilityMeasure μ]
      [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β) (t : ℕ), N ≤ t+2 →
      Exchange.defect μ β hβ (aCube (aDouble t)) t ≤ s →
      excess μ β hβ (aCube (aDouble (next^[n] t))) (next^[n] t) ≤ u := by
  induction h with
  | init hi =>
    refine ⟨0,?_⟩
    intro g μ _ _ _ β hβ t _ he
    rw [Function.iterate_zero_apply]
    exact start hi he (aX_antitone μ β hβ _ (by unfold aDouble; omega))
      (aX_doubling μ β hβ _ _)
  | @step n u v a b c _ hstep ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := finite_step hstep
    refine ⟨max N M,?_⟩
    intro g μ _ _ _ β hβ t ht he
    rw [Function.iterate_succ_apply']
    exact hM μ β hβ _ (le_trans ((le_max_right _ _).trans ht)
      (Nat.add_le_add_right (length_ge t n) 2)) (hN μ β hβ t ((le_max_left _ _).trans ht) he)

#print axioms length_bound
#print axioms spatial
#print axioms finite_step
#print axioms bound
end YangMills.PurityGap.Fraction
