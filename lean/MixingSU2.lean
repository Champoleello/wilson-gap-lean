import MixingCriterion
import FixedSU2

/-! Opposite-slice tests for the pinned SU(2) family. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.Extraction YM.EveryPhase Filter
open YangMills.PurityGap.Rows YangMills.PurityGap.Exchange
open YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core)

theorem mixing_iff (H : C.Makes) :
    (∃ t₀, McircleAlong (wilsonFamily (g := YangMills.su2) C) t₀) ↔
      Mixing.Uniform (wilsonFamily (g := YangMills.su2) C) :=
  Mixing.iff_uniform C groupData H

theorem selected_mixing (hc : Context C) (m : ℕ+) (hm : 2 ≤ m.val)
    (h : ∃ᶠ p in atTop, ∃ᶠ k in atTop,
      Mixing.oppositeTV (wilsonFamily (g := YangMills.su2) C) m k p ≤ 1/73) :
    SelectedGap C (Real.log 360 / Fraction.cap 13 ((2*m.val:ℕ):ℝ)) := by
  apply selected_integer C hc (2*m.val) (by omega)
  exact h.mono fun p hp => hp.mono fun k =>
    (Mixing.test (wilsonFamily (g := YangMills.su2) C)
      (beta_nonneg (g := YangMills.su2) C hc.2.1 k p) m).1

theorem all_late_mixing {S : Table C.book} {f : Order}
    (F : Spec.Final C f S) (L : Almanac F) (H : C.Makes) (m : ℕ+) (hm : 2 ≤ m.val)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop,
      Mixing.oppositeTV (wilsonFamily (g := YangMills.su2) C) m k p ≤ 1/73) :
    Gap (g := YangMills.su2) C L (Real.log 360 / Fraction.cap 13 ((2*m.val:ℕ):ℝ)) := by
  apply all_late_integer C F L (2*m.val) (by omega)
  exact h.mono fun p hp => hp.mono fun k =>
    (Mixing.test (wilsonFamily (g := YangMills.su2) C)
      (beta_nonneg (g := YangMills.su2) C H k p) m).1

theorem open_problem :
    ∃ D : Family YangMills.su2.core, Context D ∧
      ∀ (m : ℕ+), 2 ≤ m.val →
        (∃ᶠ p in atTop, ∃ᶠ k in atTop, Mixing.oppositeTV
          (wilsonFamily (g := YangMills.su2) D) m k p ≤ 1/73) →
        SelectedGap D (Real.log 360 / Fraction.cap 13 ((2*m.val:ℕ):ℝ)) := by
  obtain ⟨D,hD⟩ := context_exists
  exact ⟨D,hD,selected_mixing D hD⟩

#print axioms mixing_iff
#print axioms selected_mixing
#print axioms all_late_mixing
#print axioms open_problem
end YangMills.PurityGap.SU2
