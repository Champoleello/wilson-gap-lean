import SU2Cofinal
import FundamentalBox
import GibbsCriterion

/-! Tests on the defining representation of SU(2) with the actual Haar law.
The finite example does not identify a point on the tuned trajectory. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.EveryPhase YM.Extraction
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Gibbs
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Two periodic boxes of sizes 8³ × 4 and 8³ × 8, at a strictly positive
coupling. These are witness boxes and are not the continuum family side. -/
theorem finite_positive :
    0 < (1/268435456 : ℝ) ∧
    Gibbs.psi (g := YangMills.su2) YangMills.su2.core.probHaar 4 (1/268435456) ≤ 1/4097 :=
  Fundamental.finite_positive

variable (C : Family YangMills.su2.core)

/-- Certified action means on all sufficiently large rows keep F and L. -/
theorem everyPhase_grid {S : Table C.book} {f : Order}
    (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : GridAlong (wilsonFamily (g := YangMills.su2) C) T) :
    Gap (g := YangMills.su2) C L (Real.log (63/32:ℝ) / (256*T)) :=
  everyPhase44 C F L (Gibbs.along _ h)

/-- The selected-extraction version allows arbitrarily fine cutoffs on
each of arbitrarily many volume rows. -/
theorem selected_grid (hc : Context C) {T : ℝ}
    (h : GridOften (wilsonFamily (g := YangMills.su2) C) T) :
    SelectedGap C (Real.log (63/32:ℝ) / (256*T)) := by
  simpa only [Packet5.NativeMcircleBudget.rate, show (2:ℝ)^8 = 256 by norm_num] using
    select_of_certificate C hc cert44 (Gibbs.often _ h)

#print axioms finite_positive
#print axioms everyPhase_grid
#print axioms selected_grid
end YangMills.PurityGap.SU2
