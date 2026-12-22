import WindowTransfer

/-! An incoming power law at logarithmic physical times gives every
spectral lower bound strictly below the ratio of the two slopes. -/
noncomputable section
namespace YangMills.PurityGap.Window
open Filter YM YM.Extraction YM.EveryPhase
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Packet5.NativeBudgetInterface
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem log_cost {V c : ℝ} (hv : 1 < V) (hc : 0 < c) (h : (16*c)^2 ≤ V) :
    8*(c*Real.log V) ≤ V := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hv)
  have he := Real.log_le_sub_one_of_pos hp
  rw [Real.log_sqrt (by linarith : 0 ≤ V)] at he
  have hs : 16*c ≤ Real.sqrt V := (Real.le_sqrt (by positivity) (by linarith)).mpr h
  have hx := mul_le_mul_of_nonneg_right hs hp.le
  rw [← sq,Real.sq_sqrt (by linarith : 0 ≤ V)] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left (show Real.log V ≤ 2*Real.sqrt V by linarith) hc.le]

theorem power_le {A V a c M : ℝ} (hb : M*c < a)
    (h : 16384*A/(a-M*c) ≤ Real.log V) :
    A * Real.exp (-(a*Real.log V)) ≤ tol M (c*Real.log V) := by
  have he : 16384*A ≤ Real.exp ((a-M*c)*Real.log V) := by
    have hh := (div_le_iff₀ (sub_pos.mpr hb)).mp h
    linarith only [hh,Real.add_one_le_exp ((a-M*c)*Real.log V)]
  have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(a*Real.log V))).le
  rw [← Real.exp_add,show (a-M*c)*Real.log V + -(a*Real.log V) = -(M*(c*Real.log V)) by ring] at hs
  unfold tol
  linarith only [hs]

variable (C : Family g.core)

def LogRow (A a c : ℝ) (k p : ℕ) : Prop :=
  let v := Real.log (volumePeriod C p)
  SeedRow (wilsonFamily C) (A * Real.exp (-(a*v))) (c*v) k p

theorem late {a c M : ℝ} (hc : 0 < c) (hb : M*c < a) (A : ℝ) :
    ∀ᶠ p in atTop, ∀ k, LogRow C A a c k p → Hit C M k p := by
  have hv : Tendsto (volumePeriod C) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop
  filter_upwards [hv.eventually (eventually_gt_atTop 1),
    hv.eventually (eventually_ge_atTop ((16*c)^2)),
    (Real.tendsto_log_atTop.comp hv).eventually (eventually_ge_atTop (16384*A/(a-M*c)))]
      with p hp hq hr
  rintro k ⟨P,hP,hcut,z,w,hs⟩
  exact ⟨_,mul_pos hc (Real.log_pos hp),log_cost hp hc hq,P,hP,hcut,z,w,
    hs.trans (power_le hb hr)⟩

theorem log_gap {f : Order} {S : Table C.book} (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {M A a c : ℝ} (hm : 0 < M) (hc : 0 < c)
    (hb : M*c < a) (h : Often u (LogRow C A a c)) :
    Gap C L M :=
  gaps C F L _ O hm ((h.and_eventually (u.per.cofinal.eventually (late C hc hb A))).mono
    fun _ hi => hi.1.mono fun _ hk => hi.2 _ hk)

theorem log_prescribed {f : Order} {S : Table C.book} (F : Spec.Final C f S) (L : Almanac F)
    {A a c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop, LogRow C A a c k p) :
    ∀ M : ℝ, 0 < M → M < a/c → Gap C L M := by
  intro M hm hb
  apply log_gap C F L _ F.room.ordered hm hc ((lt_div_iff₀ hc).mp hb) (A := A)
  exact (f.per.cofinal.eventually h).frequently.mono fun _ hi =>
    (f.mesh.cofinal.eventually hi).frequently

#print axioms log_cost
#print axioms power_le
#print axioms late
#print axioms log_gap
#print axioms log_prescribed
end YangMills.PurityGap.Window

