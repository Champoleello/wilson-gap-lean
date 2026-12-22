import FractionScalar

/-! A chain records exact bounds on the excited trace. The strict margin
in the temporal inequality pays for rounding 4P/3 down to an integer. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rate
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Start (s u : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ 0 < u ∧ u < 1 ∧ 1+u^2 ≤ (1-s/16)^16 * (1+u)^2

theorem start {x y s u : ℝ} (hs : Start s u) (h : 2*x-y ≤ s)
    (hy : y ≤ x) (hd : Real.exp y - 1 ≤ (Real.exp x - 1)^2) :
    Real.exp x - 1 ≤ u := by
  obtain ⟨_,hs',hu,hu',hq⟩ := hs
  have he : (1-s/16)^16 ≤ Real.exp (-(2*x-y)) := calc
    _ ≤ Real.exp (-s/16)^16 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp (-s/16)]) _
    _ = Real.exp (-s) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg h)
  apply (weight_iff hu.le).mp
  apply groundWeight hy hd (half hu.le hu')
  rw [quad _ hu.le]
  exact ((div_le_iff₀ (by positivity)).mpr hq).trans he

def Advance (u v a b c : ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ 0 < v ∧ u^4 < v^3 ∧ Accept v a ∧ Accept (a^2) b ∧ Accept (b^2) c

inductive Chain (s : ℝ) : ℕ → ℝ → Prop
  | init {u : ℝ} (h : Start s u) : Chain s 0 u
  | step {n : ℕ} {u : ℝ} (v a b c : ℝ) (prev : Chain s n u)
      (h : Advance u v a b c) : Chain s (n+1) (c^2)

def Certified (s : ℝ) (n : ℕ) (u : ℝ) := ∃ y, Chain s n y ∧ y ≤ u

#print axioms start
end YangMills.PurityGap.Fraction
