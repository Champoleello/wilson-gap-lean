import WindowMix
import WindowEndpoint

/-! The logarithmic test needs only one periodic box, of spatial side 4H.
The uniform lower bound is simultaneous for the full range of periods. -/
noncomputable section
namespace YangMills.PurityGap.Window
open Filter YM YM.Extraction YM.EveryPhase YangMills.PurityGap.Mixing
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows YangMills.PurityGap.ProbeGap
open YangMills.PurityGap.Packet5.NativeMcircleBudget
open YangMills.PurityGap.Packet5.NativeBudgetInterface
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core)

def OppositeLower (B : ℝ) (k p : ℕ) : Prop :=
  ∀ (H : ℕ+) (T : ℝ), 2 ≤ H.val → 0 < T → ((2*H.val:ℕ):ℝ) ≤ (C.S.denominator k).val*T →
    8*T ≤ volumePeriod C p →
    tol B T/8 < atHalf (wilsonFamily C) k p H.val ∧
    tol B T/4 < loss (wilsonFamily C) k p H.val

theorem slice_lower (hc : C.Makes) {B : ℝ} (hb : 0 < B) {k p : ℕ}
    (h : Lower C B k p) : OppositeLower C B k p := by
  intro H T hh ht hcut hv
  have he := compare (wilsonFamily C) H.val (beta_nonneg C hc k p)
    (tol_pos B T).le ((tol_small hb ht).trans (by norm_num))
  have hs : ¬SeedAt (wilsonFamily C) k p (2*H.val) (tol B T) :=
    fun hw => h T ht hv ⟨_,by omega,hcut,hw⟩
  exact ⟨lt_of_not_ge (hs ∘ he.1),lt_of_not_ge (hs ∘ he.2.1)⟩

theorem both_lower (hc : C.Makes) (ht : SeesTrace C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop,
      Lower C B k p ∧ OppositeLower C B k p := by
  obtain ⟨B,hb,h⟩ := lower C ht
  exact ⟨B,hb,h.mono fun _ hi => hi.mono fun _ hj => ⟨hj,slice_lower C hc hb hj⟩⟩

def SliceRow (A a c : ℝ) (k p : ℕ) : Prop :=
  let v := Real.log (volumePeriod C p)
  let s := A * Real.exp (-(a*v))
  ∃ H : ℕ+, 2 ≤ H.val ∧ ((2*H.val:ℕ):ℝ) ≤ (C.S.denominator k).val*(c*v) ∧
    (atHalf (wilsonFamily C) k p H.val ≤ s/8 ∨ loss (wilsonFamily C) k p H.val ≤ s/4)

theorem to_log (hc : C.Makes) {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∀ᶠ p in atTop, ∀ k, SliceRow C A a c k p → LogRow C A a c k p := by
  have hv : Tendsto (volumePeriod C) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hv).eventually (eventually_ge_atTop (A/a))]
    with p hp
  intro k h
  obtain ⟨H,hH,hcut,hh⟩ := h
  have he : A ≤ a*Real.log (volumePeriod C p) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hp
  have hs : A*Real.exp (-(a*Real.log (volumePeriod C p))) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [he,Real.add_one_le_exp (a*Real.log (volumePeriod C p))]
  have hm := compare (wilsonFamily C) H.val (beta_nonneg C hc k p) (by positivity) hs
  exact ⟨2*H.val,by omega,hcut,hh.elim hm.1 hm.2.1⟩

theorem slice_gap {f : Order} {S : Table C.book} (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c)
    (h : Often u (SliceRow C A a c)) : Gap C L (a/c) :=
  exact_log_gap C F L _ O ha hc (A := A)
    ((h.and_eventually (u.per.cofinal.eventually (to_log C F.room.cutoff hA ha))).mono
      fun _ hi => hi.1.mono fun _ hk => hi.2 _ hk)

#print axioms slice_lower
#print axioms both_lower
#print axioms to_log
#print axioms slice_gap
end YangMills.PurityGap.Window

