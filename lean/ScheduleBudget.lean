import YM.Source.Construction
import YM.Gauge.Casimir
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable one-sided budget on the actual schedule. This file proves
the growth bound on the running coupling. It assumes no dyadic mesh. -/
noncomputable section
namespace YangMills.PurityGap.ScheduleBudget
open YM
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- A telescope for the *fine* endpoint in each increment. -/
def reserve (B d : ℝ) (i : ℕ) := 1 / (d * (B + ((i:ℝ) + 1/2)*d))

theorem midpoint {x d : ℝ} (hd : 0 < d) (hx : d/2 < x) :
    1/x^2 ≤ 1/(d*(x-d/2)) - 1/(d*(x+d/2)) := by
  have ha : 0 < x-d/2 := by linarith
  have h0 : 0 < x := by linarith
  have hb : 0 < x+d/2 := by linarith
  have he : 1/(d*(x-d/2)) - 1/(d*(x+d/2)) = 1/((x-d/2)*(x+d/2)) := by
    have haux (a b : ℝ) (ha' : 0 < a) (hb' : 0 < b) (he : b-a=d) :
        1/(d*a) - 1/(d*b) = 1/(a*b) := by
      field_simp
      linarith
    exact haux _ _ ha hb (by ring)
  rw [he]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos ha hb) (by nlinarith [sq_nonneg d])

theorem spend {B d y : ℝ} (hB : 0 < B) (hd : 0 < d) (i : ℕ)
    (hy : B + ((i:ℝ)+1)*d ≤ y) :
    1/y^2 ≤ reserve B d i - reserve B d (i+1) := by
  let x := B + ((i:ℝ)+1)*d
  have hx : d/2 < x := by
    dsimp [x]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le]
  have hx0 : 0 < x := by linarith
  apply (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hx0)
    (pow_le_pow_left₀ hx0.le hy 2)).trans
  unfold reserve
  push_cast
  rw [show B + ((i:ℝ)+1/2)*d = x-d/2 by dsimp [x]; ring,
    show B + ((i:ℝ)+1+1/2)*d = x+d/2 by dsimp [x]; ring]
  exact midpoint hd hx

/-- Only upper increments matter. The error e may have either sign and
its partial sums need only be bounded above along the target cutoffs. -/
theorem telescope (v b e : ℕ → ℝ) {B d A : ℝ}
    (hB : 0 < B) (hd : 0 < d) (hA : 0 ≤ A)
    (hb : ∀ i : ℕ, B + ((i:ℝ)+1)*d ≤ b (i+1))
    (hstep : ∀ i, v (i+1) - v i ≤ A/(b (i+1))^2 + e i) (n : ℕ) :
    v n + A * reserve B d n ≤ v 0 + A * reserve B d 0 + ∑ i ∈ Finset.range n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_left (spend hB hd n (hb n)) hA
    rw [← mul_div_assoc, mul_one] at h
    linarith only [ih,h,hstep n]

variable {G : Gauge} (C : Family G)

def base (K : ℕ) := C.path.levels.clock.hatBeta K / 2

def stride (G : Gauge) := G.slopeConstant * Real.log 3 / 2

theorem base_pos (K : ℕ) : 0 < base C K := by
  unfold base
  linarith only [C.path.levels.fits.delayed K]

theorem stride_pos (hG : G.Simple) : 0 < stride G :=
  div_pos (mul_pos (Gauge.slopeConstant_pos hG) (Real.log_pos (by norm_num))) (by norm_num)

theorem base_step (hG : G.Simple) (k : ℕ) : base C k + stride G ≤ base C (k+1) := by
  have hl : Real.log 3 ≤ Real.log (C.S.block k).val :=
    Real.log_le_log (by norm_num) (by exact_mod_cast C.S.block_large k)
  unfold base stride RG.Calendar.hatBeta
  rw [Schedule.scale_succ]
  linarith only [mul_le_mul_of_nonneg_left hl (Gauge.slopeConstant_pos hG).le]

/-- Linear lower envelope, uniform in the volume index, including the offset.
No monotonicity of the actual tuned beta is needed. -/
theorem beta_lower (hG : G.Simple) (H : C.Makes) (K p i : ℕ) :
    base C K + (i:ℝ)*stride G ≤ C.beta (K+i) p := by
  have he : base C K + (i:ℝ)*stride G ≤ base C (K+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [ih,base_step C hG (K+i)]
  exact he.trans (H.wilson.represents (K+i) p (K+i) le_rfl).band.1

/-- Every fixed ceiling is crossed uniformly in p. A bounded-coupling
certificate alone cannot supply the required tail of the physical family. -/
theorem beyond (hG : G.Simple) (H : C.Makes) (R : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ p : ℕ, R < C.beta k p := by
  obtain ⟨k₀,hk⟩ := exists_nat_gt (R / stride G)
  refine ⟨k₀, fun k h p => ?_⟩
  have hd := stride_pos hG
  have hh := (div_lt_iff₀ hd).mp hk
  have hh' := mul_le_mul_of_nonneg_right (show (k₀:ℝ) ≤ k by exact_mod_cast h) hd.le
  have hl := beta_lower C hG H 0 p k
  rw [zero_add] at hl
  linarith only [base_pos C 0, hh, hh', hl]

def cost (K : ℕ) (A : ℝ) := A * reserve (base C K) (stride G) 0

theorem at_cutoff (hG : G.Simple) (H : C.Makes) (K p : ℕ) (v e : ℕ → ℝ)
    {A E s : ℝ} (ha : 0 ≤ A)
    (inc : ∀ i, v (i+1) - v i ≤ A/(C.beta (K+(i+1)) p)^2 + e i)
    (room : v 0 + cost C K A + E ≤ s)
    (n : ℕ) (err : ∑ i ∈ Finset.range n, e i ≤ E) : v n ≤ s := by
  have hB := base_pos C K
  have hd := stride_pos hG
  have h := telescope v (fun j => C.beta (K+j) p) e hB hd ha
    (fun i => by simpa only [Nat.cast_succ] using beta_lower C hG H K p (i+1)) inc n
  have h0 : 0 ≤ A * reserve (base C K) (stride G) n := by
    unfold reserve
    positivity
  unfold cost at room
  linarith only [h,room,err,h0]

/-- Choose the integer period P at level K and keep the physical time fixed
through every (possibly non-dyadic) subsequent change of mesh. -/
def period (K : ℕ) (P : ℕ+) (i : ℕ) : ℕ+ := P * C.S.steps K i
def timeCap (K : ℕ) (P : ℕ+) : ℝ := (P.val:ℝ) / (C.S.denominator K).val

theorem timeCap_pos (K : ℕ) (P : ℕ+) : 0 < timeCap C K P := by
  unfold timeCap
  positivity

theorem period_bounds (K : ℕ) (P : ℕ+) (hP : 3 ≤ P.val) (i : ℕ) :
    3 ≤ (period C K P i).val ∧
    ((period C K P i).val:ℝ) = ((C.S.denominator (K+i)).val:ℝ) * timeCap C K P := by
  constructor
  · exact hP.trans (Nat.le_mul_of_pos_right _ (C.S.steps K i).property)
  · unfold period timeCap
    rw [Schedule.den_add,PNat.mul_coe,PNat.mul_coe]
    push_cast
    have h : ((C.S.denominator K).val:ℝ) ≠ 0 := by positivity
    field_simp

#print axioms period_bounds
#print axioms midpoint
#print axioms spend
#print axioms telescope
#print axioms base_step
#print axioms beta_lower
#print axioms beyond
#print axioms at_cutoff
end YangMills.PurityGap.ScheduleBudget
