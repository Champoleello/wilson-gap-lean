import MixingWilson
import FixedCriterion

/-! A single-torus characterization of the existence of a time budget.
The integer m measures the half-period in physical units. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open YM Filter YangMills.PurityGap.Exchange YangMills.PurityGap.Saturation
open YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (W : WilsonFamily g)

def oppositeTV (m : ℕ+) (k p : ℕ) :=
  atHalf W k p (W.denominator k * m).val

def Uniform := ∃ m : ℕ+, 2 ≤ m.val ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop, oppositeTV W m k p ≤ 1/73

def Recurrent := ∃ m : ℕ+, 2 ≤ m.val ∧ ∃ᶠ p in atTop, ∃ᶠ k in atTop, oppositeTV W m k p ≤ 1/73

theorem test {k p : ℕ} (hb : 0 ≤ W.beta k p) (m : ℕ+) :
    (oppositeTV W m k p ≤ 1/73 → Fixed W (1/18) (2*m.val) k p) ∧
    (Beyond W (1/12000) m.val k p → oppositeTV W m k p ≤ 1/73) := by
  have he : length W (2*m.val) k = 2*(W.denominator k * m).val := by
    change (W.denominator k).val * (2*m.val) = 2*((W.denominator k).val * m.val)
    ring
  have ht := at_half W k p (W.denominator k * m).val hb
  unfold Fixed
  rw [he]
  refine ⟨ht.1,fun h => ht.2 (h _ ?_)⟩
  change (W.denominator k * m).val ≤ 2*(W.denominator k * m).val
  omega

variable (C : Family g.core)

theorem iff_uniform (a : Fraction.GroupData g) (H : C.Makes) :
    (∃ T, McircleAlong (wilsonFamily C) T) ↔ Uniform (wilsonFamily C) := by
  constructor
  · intro h
    obtain ⟨m,hm,hu⟩ := (uniform_tail (wilsonFamily C) (beta_nonneg C H)).mp h
      (1/12000) (by norm_num)
    let M : ℕ+ := ⟨m,by omega⟩
    exact ⟨M,show 2 ≤ m by omega, hu.mono fun p hp => hp.mono fun k =>
      (test (wilsonFamily C) (beta_nonneg C H k p) M).2⟩
  · rintro ⟨m,hm,hu⟩
    apply (integer_uniform C a H).mpr
    exact ⟨2*m.val,by omega,hu.mono fun p hp => hp.mono fun k =>
      (test (wilsonFamily C) (beta_nonneg C H k p) m).1⟩

theorem iff_recurrent (a : Fraction.GroupData g) (H : C.Makes) :
    (∃ T, SeedOften (wilsonFamily C) (1/4097) T) ↔ Recurrent (wilsonFamily C) := by
  constructor
  · intro h
    obtain ⟨m,hm,hu⟩ := (recurrent_tail (wilsonFamily C) (beta_nonneg C H)).mp h
      (1/12000) (by norm_num)
    let M : ℕ+ := ⟨m,by omega⟩
    exact ⟨M,show 2 ≤ m by omega,hu.mono fun p hp => hp.mono fun k =>
      (test (wilsonFamily C) (beta_nonneg C H k p) M).2⟩
  · rintro ⟨m,hm,hu⟩
    apply (integer_recurrent C a H).mpr
    exact ⟨2*m.val,by omega,hu.mono fun p hp => hp.mono fun k =>
      (test (wilsonFamily C) (beta_nonneg C H k p) m).1⟩

#print axioms test
#print axioms iff_uniform
#print axioms iff_recurrent
end YangMills.PurityGap.Mixing
