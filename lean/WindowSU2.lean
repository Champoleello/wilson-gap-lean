import WindowSlice
import FractionSU2

/-! The selected context and the non-vanishing estimates for the actual
SU(2) family require no smallness premise on the two partition functions. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.Extraction YM.EveryPhase Filter
open YangMills.PurityGap.Rows YangMills.PurityGap.Window
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core)

theorem barrier (hc : Context C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop,
      Lower (g := YangMills.su2) C B k p ∧ OppositeLower (g := YangMills.su2) C B k p :=
  both_lower (g := YangMills.su2) C hc.2.1 (sees C hc)

theorem log_late {f : Order} {S : Table C.book}
    (F : Spec.Final C f S) (L : Almanac F)
    {A a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop, LogRow (g := YangMills.su2) C A a c k p) :
    Gap (g := YangMills.su2) C L (a/c) :=
  exact_prescribed (g := YangMills.su2) C F L ha hc h

theorem log_selected (hx : Context C)
    {A a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∃ᶠ p in atTop, ∃ᶠ k in atTop, LogRow (g := YangMills.su2) C A a c k p) :
    SelectedGap C (a/c) := by
  obtain ⟨u,hu⟩ := selectVolumes h
  let p : Order := ⟨Sequence.full, u⟩
  obtain ⟨q,S,F,L,ho,hpr,hn,hv,hw⟩ := hx.2.2.2 p
  exact ⟨p.refine q,S,F,L,ho,hpr,hn,hv,hw,
    exact_log_gap (g := YangMills.su2) C F L _ ho ha hc (hu q.per)⟩

theorem slice_late {f : Order} {S : Table C.book}
    (F : Spec.Final C f S) (L : Almanac F)
    {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop, SliceRow (g := YangMills.su2) C A a c k p) :
    Gap (g := YangMills.su2) C L (a/c) := by
  apply slice_gap (g := YangMills.su2) C F L _ F.room.ordered hA ha hc
  exact (f.per.cofinal.eventually h).frequently.mono fun _ hi =>
    (f.mesh.cofinal.eventually hi).frequently

theorem slice_selected (hx : Context C)
    {A a c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c)
    (h : ∃ᶠ p in atTop, ∃ᶠ k in atTop, SliceRow (g := YangMills.su2) C A a c k p) :
    SelectedGap C (a/c) := by
  obtain ⟨u,hu⟩ := selectVolumes h
  let p : Order := ⟨Sequence.full,u⟩
  obtain ⟨q,S,F,L,ho,hpr,hn,hv,hw⟩ := hx.2.2.2 p
  exact ⟨p.refine q,S,F,L,ho,hpr,hn,hv,hw,
    slice_gap (g := YangMills.su2) C F L _ ho hA ha hc (hu q.per)⟩

/-- B is fixed before the choice of rates, tests and periods. -/
theorem logarithmic_reduction :
    ∃ (D : Family YangMills.su2.core) (B : ℝ), Context D ∧ 0 < B ∧
      (∀ᶠ p in atTop, ∀ᶠ k in atTop,
        Lower (g := YangMills.su2) D B k p ∧ OppositeLower (g := YangMills.su2) D B k p) ∧
      ∀ A a c : ℝ, 0 < a → 0 < c →
        (∃ᶠ p in atTop, ∃ᶠ k in atTop, LogRow (g := YangMills.su2) D A a c k p) →
          SelectedGap D (a/c) := by
  obtain ⟨D,hD⟩ := context_exists
  obtain ⟨B,hB,h⟩ := barrier D hD
  exact ⟨D,B,hD,hB,h,fun _ _ _ ha hc hh => log_selected D hD ha hc hh⟩

#print axioms barrier
#print axioms log_late
#print axioms log_selected
#print axioms slice_late
#print axioms slice_selected
#print axioms logarithmic_reduction
end YangMills.PurityGap.SU2

