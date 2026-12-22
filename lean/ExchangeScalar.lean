import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar arithmetic for the exchange estimate. No lattice statement is assumed here. -/
noncomputable section
namespace YangMills.PurityGap.Exchange
set_option autoImplicit false

def Q (u : ℝ) : ℝ := u^2 + (1-u)^2

/-- Cancel the three ground energies before estimating the thermal errors.
The lengths are T, 2T and 4T in the three exchange identities. -/
theorem cancel {T a b c x y z u v w : ℝ}
    (e₁ : 2*T*a + u = T*b + x)
    (e₂ : 2*(2*T)*a + v = T*c + y)
    (e₃ : 2*(2*T)*b + w = 2*T*c + z)
    (hu : 0 ≤ u) (hv : v ≤ u) (hw : 0 ≤ w) :
    2*y-z ≤ 4*x := by
  linarith only [e₁,e₂,e₃,hu,hv,hw]

/-- Purity controls the largest probability. The branch above 1/2 is essential. -/
theorem groundWeight {x y r : ℝ} (hxy : y ≤ x)
    (hd : Real.exp y - 1 ≤ (Real.exp x - 1)^2)
    (hr : 1/2 < r) (h : Q r ≤ Real.exp (-(2*x-y))) :
    r ≤ Real.exp (-x) := by
  let q := Real.exp (-x)
  have he : Real.exp (-(2*x-y)) = Real.exp y * q^2 := by
    rw [show -(2*x-y) = y + (-x + -x) by ring, Real.exp_add, Real.exp_add, pow_two]
  have h1 : Real.exp (-(2*x-y)) ≤ q := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(2*x-y)) ≤ Q q := by
    have hh := mul_le_mul_of_nonneg_right hd (sq_nonneg q)
    have hq : (Real.exp x - 1) * q = 1 - q := by
      rw [sub_mul, one_mul, show Real.exp x * q = 1 from
        by unfold q; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    rw [← mul_pow, hq] at hh
    rw [he]; unfold Q; linarith
  have hq : 1/2 ≤ q := by
    have hhalf : 1/2 ≤ Q r := by unfold Q; nlinarith [sq_nonneg (2*r-1)]
    exact hhalf.trans (h.trans h1)
  change r ≤ q
  by_contra! hlt
  have hh := h.trans h2
  unfold Q at hh
  nlinarith only [hh, mul_pos (sub_pos.mpr hlt) (show 0 < r+q-1 by linarith only [hr,hq])]

theorem growWeight {s x y r b : ℝ} (hc : 2*x-y ≤ 4*s)
    (hxy : y ≤ x) (hd : Real.exp y - 1 ≤ (Real.exp x - 1)^2)
    (hb : 0 ≤ b) (hs : b ≤ Real.exp (-s))
    (hr : 1/2 < r) (h : Q r ≤ b^4) : r ≤ Real.exp (-x) := by
  refine groundWeight hxy hd hr (h.trans ((pow_le_pow_left₀ hb hs 4).trans ?_))
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

/-- A lower bound at time P gives one at time 2P on the same spatial box. -/
theorem doubleWeight {x y r b : ℝ}
    (hd : Real.exp y - 1 ≤ (Real.exp x - 1)^2)
    (hb : 0 < b) (hb1 : b ≤ Real.exp (-x)) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (h : r * Q b ≤ b^2) : r ≤ Real.exp (-y) := by
  have hb2 : Real.exp x * b ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hb1 (Real.exp_pos x).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  have hl : 0 ≤ (Real.exp x - 1)*b :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)) hb.le
  have hsq := pow_le_pow_left₀ hl (show (Real.exp x - 1)*b ≤ 1-b by linarith) 2
  rw [mul_pow] at hsq
  have ht : Real.exp y * b^2 ≤ Q b := by
    unfold Q
    linarith only [hsq,mul_le_mul_of_nonneg_right hd (sq_nonneg b)]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_right _ (pow_pos hb 2)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left ht hr).trans h

/-- Each constructor carries rational inequalities verified in the kernel.
The three middle values apply to the three spatial directions in order. -/
inductive Chain (s : ℝ) : ℕ → ℝ → Prop
  | start {b : ℝ} (hb : 1/2 < b) (h : Q b ≤ 1-s) : Chain s 0 b
  | step {n : ℕ} {u r : ℝ} (a b c : ℝ) (prev : Chain s n u)
      (h : 1/2 < a ∧ Q a ≤ u^4 ∧ 1/2 < b ∧ Q b ≤ a^4 ∧
        1/2 < c ∧ Q c ≤ b^4 ∧ 1/2 < r ∧ r * Q c ≤ c^2) : Chain s (n+1) r

theorem Chain.half {s b : ℝ} {n : ℕ} (h : Chain s n b) : 1/2 < b := by
  cases h with
  | start hb _ => exact hb
  | step _ _ _ _ h => exact h.2.2.2.2.2.2.1

def Certificate (s : ℝ) (n : ℕ) : Prop :=
  ∃ b : ℝ, Chain s n b ∧ 4097/4098 ≤ b^2

#print axioms cancel
#print axioms groundWeight
#print axioms growWeight
#print axioms doubleWeight
end YangMills.PurityGap.Exchange
