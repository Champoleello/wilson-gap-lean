import WindowTransfer
import PhysicalFloor

/-! Spectral visibility prevents arbitrarily fast suppression at *any* of
the admissible periods, including periods varying with both mesh and volume. -/
noncomputable section
namespace YangMills.PurityGap.Window
open Filter YM YM.Extraction YM.EveryPhase
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows YangMills.PurityGap.ProbeGap
open YangMills.PurityGap.Packet5.NativeBudgetInterface
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core)

theorem slope_mono {b c : ℝ} (hb : b ≤ c) {k p : ℕ} (h : Hit C c k p) :
    Hit C b k p := by
  obtain ⟨T,ht,hv,P,hP,hcut,z,w,hs⟩ := h
  refine ⟨T,ht,hv,P,hP,hcut,z,w,hs.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb ht.le))) (by norm_num)

theorem ceiling (hc : SeesTrace C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop, ¬Hit C B k p := by
  let R (t : ℝ) (k p : ℕ) := 0 < t ∧ Hit C t⁻¹ k p
  have hm : ∀ {s t : ℝ}, s ≤ t → ∀ {k p : ℕ}, R s k p → R t k p := by
    intro s t hst k p h
    have hst' : t⁻¹ ≤ s⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le h.1 hst
    exact ⟨h.1.trans_le hst, slope_mono C hst' h.2⟩
  have hr : ∀ u : Sequence, ∃ v : Sequence, ∃ t : ℝ, 0 < t ∧
      ¬ Often ⟨Sequence.full, u.after v⟩ (R t) := by
    intro u
    obtain ⟨v,f,S,F,L,O,hv⟩ := hc u
    obtain ⟨B,hB,hmax⟩ := finite_ceiling C F L hv
    refine ⟨v,B⁻¹,inv_pos.mpr hB,fun h => ?_⟩
    have hh : Often ⟨Sequence.full,u.after v⟩ (Hit C B) := by
      exact h.mono fun _ hi => hi.mono fun _ ha => by simpa only [inv_inv] using ha.2
    exact (hmax _ (gaps C F L _ O hB hh)).false
  obtain ⟨t,ht,h⟩ := floor_of_selected hm hr
  exact ⟨t⁻¹, inv_pos.mpr ht, h.mono fun _ hh => hh.mono fun _ h₀ h₁ => h₀ ⟨ht,h₁⟩⟩

def Lower (B : ℝ) (k p : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → 8*T ≤ volumePeriod C p →
    ¬ SeedRow (wilsonFamily C) (tol B T) T k p

theorem lower (hc : SeesTrace C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop, Lower C B k p := by
  obtain ⟨B,hB,h⟩ := ceiling C hc
  exact ⟨B,hB,h.mono fun _ hi => hi.mono fun _ hj T ht hv hs => hj ⟨T,ht,hv,hs⟩⟩

theorem at_period {B : ℝ} {k p P : ℕ} (h : Lower C B k p)
    (hp : 3 ≤ P)
    (hv : 8*((P:ℝ)/(C.S.denominator k).val) ≤ volumePeriod C p) :
    ¬SeedAt (wilsonFamily C) k p P (tol B ((P:ℝ)/(C.S.denominator k).val)) := by
  intro hs
  have hD : 0 < ((C.S.denominator k).val:ℝ) := by positivity
  have hp' : 0 < P := by omega
  apply h ((P:ℝ)/(C.S.denominator k).val) (by positivity) hv
  refine ⟨P,hp,?_,hs⟩
  change (P:ℝ) ≤ ((C.S.denominator k).val:ℝ)* _
  field_simp
  exact le_rfl

#print axioms slope_mono
#print axioms ceiling
#print axioms lower
#print axioms at_period
end YangMills.PurityGap.Window

