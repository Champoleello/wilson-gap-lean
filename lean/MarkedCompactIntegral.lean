import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.ZMod.Basic

noncomputable section
open MeasureTheory Filter
namespace YangMills.PurityGap

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

theorem markedCompactNormBound (F : X → ℂ) (hF : Continuous F) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, ‖F x‖ ≤ b := by
  obtain ⟨b,hb⟩ := (isCompact_range hF.norm).bddAbove
  exact ⟨max b 0, le_max_right _ _, fun x => (hb (Set.mem_range_self x)).trans (le_max_left _ _)⟩

theorem markedCompactIntegralContinuous [FirstCountableTopology X] (μ : Measure Y) [IsFiniteMeasure μ]
    (F : X × Y → ℂ) (hF : Continuous F) :
    Continuous (fun x => ∫ y, F (x,y) ∂μ) := by
  obtain ⟨b,_,hb⟩ := markedCompactNormBound F hF
  exact continuous_of_dominated
    (fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => hb (x,y))
    (integrable_const b)
    (Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const))

theorem markedAtLeastThreeEndpoints {M : ℕ} (hM : 3 ≤ M) (c : ZMod M) :
    c+1 ≠ c ∧ c+1+1 ≠ c ∧ c+1+1 ≠ c+1 := by
  have h1 : (1 : ZMod M) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 1 M).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have h2 : (2 : ZMod M) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  exact ⟨fun h => h1 (add_left_cancel (show c+1 = c+0 by simpa using h)),
    fun h => h2 (add_left_cancel (show c+2 = c+0 by
      rw [show (2 : ZMod M) = 1+1 by norm_num, ← add_assoc, add_zero]
      exact h)),
    fun h => h1 (add_left_cancel (show (c+1)+1 = (c+1)+0 by simpa using h))⟩

#print axioms markedCompactNormBound
#print axioms markedCompactIntegralContinuous
#print axioms markedAtLeastThreeEndpoints
end YangMills.PurityGap
