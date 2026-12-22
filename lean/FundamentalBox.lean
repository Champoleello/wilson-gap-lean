import FundamentalSU2
import CenterEscape
import CenterMatrices

/-! Finite tests for the actual matrix group, independent of the much larger
existence construction. The two regimes do not tune the coupling. -/
noncomputable section
namespace YangMills.PurityGap.Fundamental
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def haar : Measure gauge.image := gauge.core.probHaar

local instance prob : IsProbabilityMeasure haar :=
  inferInstanceAs (IsProbabilityMeasure gauge.core.probHaar)

local instance invariant : haar.IsHaarMeasure :=
  inferInstanceAs gauge.core.probHaar.IsHaarMeasure

theorem finite_positive :
    0 < (1/268435456 : ℝ) ∧
    Gibbs.psi (g := gauge) haar 4 (1/268435456) ≤ 1/4097 :=
  ⟨by norm_num, Gibbs.positive_example (g := gauge) haar⟩

theorem obstruction (P : ℕ) [NeZero P] (hP : 2 ≤ P)
    {s : ℝ} (hs : s < Real.log 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B, s <
      2 * Real.log (rectangularWilsonPartition gauge (2*P) P β haar) -
        Real.log (rectangularWilsonPartition gauge (2*P) (2*P) β haar) :=
  Center.fixed_defect (g := gauge) haar defining minus defining_minus minus_central P hP hs

#print axioms finite_positive
#print axioms obstruction
end YangMills.PurityGap.Fundamental
