import RateScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A spatial step at time Q = floor(4P/3), before time reaches
the old spatial extent 2P. The powers 3 and 2 below encode 2P/Q ≥ 3/2. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem cancel {T A a b c x y z u v w : ℝ} (ht : 0 < T)
    (lo : 3*T ≤ 2*A) (hi : A ≤ 2*T)
    (e₁ : A*a + u = T*b + x)
    (e₂ : 2*T*a + v = T*c + y)
    (e₃ : 2*T*b + w = A*c + z)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : v ≤ u) (hw : 0 ≤ w) :
    3*y - 2*z ≤ 4*x := by
  have he : A*y - T*z = 2*T*x - (2*T*u - A*v) - T*w := by
    linear_combination 2*T*e₁ - A*e₂ + T*e₃
  have hh : A*v ≤ 2*T*u :=
    (mul_le_mul_of_nonneg_right hi hv).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hh,mul_nonneg ht.le hw,mul_le_mul_of_nonneg_right lo hy]

/-- At time Q write the excited trace as x². The function tested in
the comparison is increasing on the required branch 0 ≤ x ≤ 1. -/
def ratio (x : ℝ) : ℝ := (1+x^2)^3 / (1+x^3)^2

theorem ratio_strict : StrictMonoOn ratio (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have := hx.1
    positivity
  intro x hx
  rw [interior_Icc] at hx
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have d₂ := (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)).pow 3
  have d₃ := (((hasDerivAt_id' x).pow 3).const_add (1:ℝ)).pow 2
  have d := d₂.fun_div d₃ (by dsimp; positivity)
  simp only [Pi.pow_apply] at d
  have he : deriv ratio x = 6*x*(1-x)*(1+x^2)^2 / (1+x^3)^3 := by
    unfold ratio
    rw [d.deriv]
    dsimp
    field_simp
    ring
  rw [he]
  positivity

def Accept (u r : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1/6 ∧ 0 < r ∧ r ≤ 1 ∧ (1+u)^4 * (1+r^3)^2 ≤ (1+r^2)^3

theorem expNat (x : ℝ) (n : ℕ) : Real.exp ((n:ℝ)*x) = Real.exp x ^ n :=
  Real.exp_nat_mul x n

theorem compare {x y z u r : ℝ}
    (hu : Real.exp x - 1 ≤ u) (hy : 0 ≤ y)
    (ht : z ≤ y) (hd : (Real.exp z - 1)^2 ≤ (Real.exp y - 1)^3)
    (h : 3*y - 2*z ≤ 4*x) (ha : Accept u r) : Real.exp y - 1 ≤ r^2 := by
  obtain ⟨hu₀,hu₁,hr₀,hr₁,hr⟩ := ha
  have hx : Real.exp x ≤ 1+u := by linarith only [hu]
  have h4 : Real.exp (4*x) ≤ (1+u)^4 := by
    have he := expNat x 4
    norm_num at he
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hx _
  have hb : Real.exp y ≤ 2 := calc
    _ ≤ Real.exp (4*x) := Real.exp_le_exp.mpr (by linarith only [ht,h])
    _ ≤ (1+u)^4 := h4
    _ ≤ (1+(1:ℝ)/6)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [hu₁]) _
    _ ≤ 2 := by norm_num
  let a := Real.sqrt (Real.exp y - 1)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2 = Real.exp y - 1 := Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hy))
  have ha₁ : a ≤ 1 := by nlinarith only [ha₂,hb]
  have ha₃ : Real.exp z ≤ 1+a^3 := by
    rw [← ha₂,← pow_mul,show 2*3=3*2 by decide,pow_mul] at hd
    by_contra! hlt
    exact hd.not_gt (pow_lt_pow_left₀ (show a^3 < Real.exp z - 1 by linarith)
      (by positivity) (by decide))
  have hm := (Real.exp_le_exp.mpr h).trans h4
  have e3 := expNat y 3
  have e2 := expNat z 2
  norm_num at e3 e2
  rw [Real.exp_sub,e3,e2,div_le_iff₀ (by positivity)] at hm
  have hl : ratio a ≤ (1+u)^4 := by
    unfold ratio
    rw [div_le_iff₀ (by positivity),ha₂,show 1+(Real.exp y - 1) = Real.exp y by ring]
    exact hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ha₃ 2)
      (by positivity))
  have hr' : (1+u)^4 ≤ ratio r := (le_div_iff₀ (by positivity)).mpr hr
  have he : a ≤ r := by
    by_contra! hlt
    exact (hl.trans hr').not_gt (ratio_strict ⟨hr₀.le,hr₁⟩ ⟨ha₀,ha₁⟩ hlt)
  rw [← ha₂]
  exact pow_le_pow_left₀ ha₀ he 2

#print axioms cancel
#print axioms ratio_strict
#print axioms compare
end YangMills.PurityGap.Fraction
