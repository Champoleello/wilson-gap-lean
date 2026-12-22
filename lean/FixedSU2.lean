import FractionSU2
import FixedCriterion
import TraceDecay

/-! A single integer in physical units suffices. A successful test must
still recur in both indices, or hold eventually in each for the same-F route. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.Extraction YM.EveryPhase Filter
open YangMills.PurityGap.Rows YangMills.PurityGap.Exchange
open YangMills.PurityGap.Saturation YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core)

theorem one_integer (H : C.Makes) :
    (∃ t₀, McircleAlong (wilsonFamily (g := YangMills.su2) C) t₀) ↔
      UniformFixed (wilsonFamily (g := YangMills.su2) C) (1/18) :=
  integer_uniform C groupData H

theorem selected_integer (hc : Context C) (m : ℕ) (hm : 3 ≤ m)
    (h : ∃ᶠ p in atTop, ∃ᶠ k in atTop,
      Fixed (wilsonFamily (g := YangMills.su2) C) (1/18) m k p) :
    SelectedGap C (Real.log 360 / Fraction.cap 13 m) :=
  selected18 C hc ⟨by exact_mod_cast (show 0 < m by omega),
    h.mono fun _ hh => hh.mono fun _ => row_fixed _ hm⟩

theorem all_late_integer {S : Table C.book} {f : Order}
    (F : Spec.Final C f S) (L : Almanac F) (m : ℕ) (hm : 3 ≤ m)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop,
      Fixed (wilsonFamily (g := YangMills.su2) C) (1/18) m k p) :
    Gap (g := YangMills.su2) C L (Real.log 360 / Fraction.cap 13 m) := by
  apply everyPhase18 C F L
  obtain ⟨p₀,hp⟩ := eventually_atTop.1 h
  refine ⟨by exact_mod_cast (show 0 < m by omega),p₀,fun p hpp => ?_⟩
  exact eventually_atTop.1 ((hp p hpp).mono fun _ => row_fixed _ hm)

theorem alternative (hc : Context C) :
    (∃ m : ℕ, 3 ≤ m ∧
        (∃ᶠ p in atTop, ∃ᶠ k in atTop, Fixed (wilsonFamily (g := YangMills.su2) C) (1/18) m k p) ∧
        SelectedGap C (Real.log 360 / Fraction.cap 13 m)) ∨
    (∀ T : ℝ, 0 < T → ProbeGap.Floor (g := YangMills.su2) C (1/18) T) := by
  by_cases h : RecurrentFixed (wilsonFamily (g := YangMills.su2) C) (1/18)
  · obtain ⟨m,hm,hh⟩ := h
    exact .inl ⟨m,hm,hh,selected_integer C hc m hm hh⟩
  · exact .inr ((escape_iff C groupData hc.2.1).mp h)

#print axioms one_integer
#print axioms selected_integer
#print axioms all_late_integer
#print axioms alternative
end YangMills.PurityGap.SU2
