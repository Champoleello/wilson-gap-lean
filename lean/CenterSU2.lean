import SU2Endpoint
import FundamentalBox

/-! A necessary condition on any proposed witness for the concrete group.
The order of the limits in the positive criterion is left unchanged. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM Filter
open YangMills.PurityGap.Center YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core)

/-- On every fixed cube the liminf of the defect is at least log 2,
for normalized Haar measure and the fundamental representation. -/
theorem finite_obstruction (P : ℕ) [NeZero P] (hP : 2 ≤ P)
    {s : ℝ} (hs : s < Real.log 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B, s <
      2 * Real.log (rectangularWilsonPartition YangMills.su2 (2*P) P β YangMills.su2.core.probHaar) -
        Real.log (rectangularWilsonPartition YangMills.su2 (2*P) (2*P) β YangMills.su2.core.probHaar) :=
  Fundamental.obstruction P hP hs

theorem escape (H : C.Makes) {s : ℝ} (hs : s < Real.log 2) (N : ℕ) :
    ∃ k₀, ∀ k ≥ k₀, ∀ p P : ℕ, 2 ≤ P →
      SeedAt (wilsonFamily (g := YangMills.su2) C) k p P s → N < P :=
  Center.escape (g := YangMills.su2) C (GaugeGroup.coreSimple YangMills.su2Simple) H
    defining minus defining_minus minus_central hs N

/-- Includes variable outer volumes and arbitrary subsequences of cutoffs. -/
theorem witness_diverges (H : C.Makes) {s : ℝ} (hs : s < Real.log 2)
    (k p P : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hw : ∀ᶠ n in atTop, 2 ≤ P n ∧
        SeedAt (wilsonFamily (g := YangMills.su2) C) (k n) (p n) (P n) s) :
    Tendsto P atTop atTop := by
  apply tendsto_atTop.2
  intro N
  obtain ⟨K,hK⟩ := escape C H hs N
  filter_upwards [hk.eventually (eventually_ge_atTop K),hw] with n hn h
  exact (hK (k n) hn (p n) (P n) h.1 h.2).le

theorem original_witness_diverges (H : C.Makes) (k p P : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hw : ∀ᶠ n in atTop, 3 ≤ P n ∧
        McircleAt (wilsonFamily (g := YangMills.su2) C) (k n) (p n) (P n)) :
    Tendsto P atTop atTop := by
  apply witness_diverges C H (lt_trans (by norm_num : (1:ℝ)/4097 < 1/2) log_lower) k p P hk
  filter_upwards [hw] with n h
  exact ⟨le_trans (by norm_num : 2 ≤ 3) h.1,(seed_iff _ _ _ _).mpr h.2⟩

#print axioms finite_obstruction
#print axioms escape
#print axioms witness_diverges
#print axioms original_witness_diverges
end YangMills.PurityGap.SU2
