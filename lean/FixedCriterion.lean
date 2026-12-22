import FixedScales
import PhysicalFloor

/-! The two hypotheses can each be tested at one integer physical time,
with every relevant index still quantified. The positive floor does not
supply any successful integer. -/
noncomputable section
namespace YangMills.PurityGap.Saturation
open YM Filter
open YangMills.PurityGap.Exchange YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {g : GaugeGroup} (C : Family g.core)

theorem integer_uniform (a : Fraction.GroupData g) (H : C.Makes) :
    (∃ T, McircleAlong (wilsonFamily C) T) ↔ UniformFixed (wilsonFamily C) (1/18) := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := (uniform_tail (wilsonFamily C)
      (beta_nonneg C H)).mp h (1/18) (by norm_num)
    exact ⟨m,hm,he.mono fun _ hh => hh.mono fun _ hu => hu _ le_rfl⟩
  · intro h
    obtain ⟨T,hT⟩ := uniform (wilsonFamily C) h
    exact ⟨_,Fraction.uniform18 C a H hT⟩

theorem integer_recurrent (a : Fraction.GroupData g) (H : C.Makes) :
    (∃ T, SeedOften (wilsonFamily C) (1/4097) T) ↔ RecurrentFixed (wilsonFamily C) (1/18) := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := (recurrent_tail (wilsonFamily C)
      (beta_nonneg C H)).mp h (1/18) (by norm_num)
    exact ⟨m,hm,he.mono fun _ hh => hh.mono fun _ hu => hu _ le_rfl⟩
  · intro h
    obtain ⟨T,hT⟩ := recurrent (wilsonFamily C) h
    exact ⟨_,Fraction.often18 C a H hT⟩

/-- This alternative concerns the criterion. Failure of its first branch
does not entail a vanishing mass gap. -/
theorem escape_iff (a : Fraction.GroupData g) (H : C.Makes) :
    ¬ RecurrentFixed (wilsonFamily C) (1/18) ↔
      ∀ T : ℝ, 0 < T → ProbeGap.Floor C (1/18) T := by
  constructor
  · intro hn T ht
    apply ProbeGap.of_tail C ht
    by_contra he
    have hh : SeedOften (wilsonFamily C) (1/18) T :=
      ⟨ht,by simpa only [not_eventually,not_not] using he⟩
    exact hn ((integer_recurrent C a H).mp ⟨_,Fraction.often18 C a H hh⟩)
  · intro h hu
    obtain ⟨T,hT⟩ := recurrent (wilsonFamily C) hu
    exact (lt_irrefl T) (ProbeGap.incompatible C (h T hT.1) hT)

#print axioms integer_uniform
#print axioms integer_recurrent
#print axioms escape_iff
end YangMills.PurityGap.Saturation
