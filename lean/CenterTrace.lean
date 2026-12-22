import ExchangeThreshold

/-! Spectral step on a fixed spatial cube. A trace smaller than two by
a fixed margin would force near-purity after finitely many time doublings,
uniformly in the coupling. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

theorem decay (L : Fin 3 → ℕ+) (t : ℕ) {r : ℝ} (hr : r ≤ 1)
    (hy : Real.exp (aX μ β hβ L t) - 1 ≤ r) (j : ℕ) :
    Real.exp (aX μ β hβ L (aDouble^[j] t)) - 1 ≤ r ∧
    Real.exp (aX μ β hβ L (aDouble^[j] t)) - 1 ≤ r^j := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    exact ⟨hy,hy.trans hr⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have hn : 0 ≤ Real.exp (aX μ β hβ L (aDouble^[j] t)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (aX_nonneg μ β hβ _ _))
    have h := aX_doubling μ β hβ L (aDouble^[j] t)
    rw [pow_two] at h
    exact ⟨h.trans ((mul_le_of_le_one_left hn (ih.1.trans hr)).trans ih.1),
      h.trans (mul_le_mul ih.2 ih.1 hn (hn.trans ih.2))⟩

theorem cube_split (l t : ℕ) :
    Real.log (rectangularWilsonPartition g (aLength l).val (aLength t).val β μ) =
      aLengthR t * aGroundLog μ β hβ (aCube l) + aX μ β hβ (aCube l) t := by
  rw [← aCubePartition_eq_public]
  exact an_logPartition_split (L := aCube l) μ β hβ (aLength t).val
    (by unfold aLength; dsimp; omega)

theorem cube_log (l t m : ℕ) [NeZero m] (e : m = (aLength t).val) :
    2 * Real.log (rectangularWilsonPartition g (aLength l).val m β μ) -
      Real.log (rectangularWilsonPartition g (aLength l).val (2*m) β μ) =
        defect μ β hβ (aCube l) t := by
  subst m
  have he (u v : ℕ) [NeZero u] [NeZero v] (h : u=v) :
      rectangularWilsonPartition g (aLength l).val u β μ =
        rectangularWilsonPartition g (aLength l).val v β μ := by
    subst v; rfl
  rw [he _ _ (aLength_double t).symm, cube_split μ β hβ l t, cube_split μ β hβ l (aDouble t),
      aLengthR_double]
  unfold defect
  ring

theorem near_pure (l t m : ℕ) [NeZero m] (e : m = (aLength t).val)
    (h : Real.exp (aX μ β hβ (aCube l) t) - 1 ≤ 1/16) :
    (7/8:ℝ) * (rectangularWilsonPartition g (aLength l).val m β μ)^2 ≤
      rectangularWilsonPartition g (aLength l).val (2*m) β μ := by
  have hp := rectangularWilsonPartition_pos g (aLength l).val m β μ
  have hq := rectangularWilsonPartition_pos g (aLength l).val (2*m) β μ
  have hx : 2 * Real.log (rectangularWilsonPartition g (aLength l).val m β μ) -
      Real.log (rectangularWilsonPartition g (aLength l).val (2*m) β μ)
        ≤ 2 * aX μ β hβ (aCube l) t := by
    rw [cube_log μ β hβ l t m e]
    exact sub_le_self _ (aX_nonneg μ β hβ _ _)
  have he := (logPurityIffCross hp hq).mp hx
  rw [two_mul, Real.exp_add, ← pow_two] at he
  have hh : Real.exp (aX μ β hβ (aCube l) t) ≤ 17/16 := by linarith only [h]
  have hw := he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hh 2) hq.le)
  linarith only [hw,hq]

#print axioms decay
#print axioms cube_log
#print axioms near_pure
end YangMills.PurityGap.Center
