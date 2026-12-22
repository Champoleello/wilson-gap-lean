import SU2Cofinal
import RateEndpoint

/-! The improved exponents at the concrete gauge group. Arbitrarily fine
cutoffs in arbitrarily many volume rows suffice for a selected extraction. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.EveryPhase YM.Extraction
open YangMills.PurityGap.Rows YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core) {S : Table C.book} {f : Order}

theorem improved (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily (g := YangMills.su2) C) t₀) :
    Gap (g := YangMills.su2) C L (Real.log 124 / t₀) :=
  Rate.improved (g := YangMills.su2) C F L hMc

theorem improved44 (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily (g := YangMills.su2) C) (1/44) T) :
    Gap (g := YangMills.su2) C L (Real.log 1180 / (256*T)) :=
  Rate.improved44 (g := YangMills.su2) C F L h

theorem selected_improved44 (hc : Context C) {T : ℝ}
    (h : SeedOften (wilsonFamily (g := YangMills.su2) C) (1/44) T) :
    SelectedGap C (Real.log 1180 / (256*T)) := by
  obtain ⟨ht,hp⟩ := h
  obtain ⟨u,hu⟩ := selectVolumes hp
  let p : Order := ⟨Sequence.full, u⟩
  obtain ⟨q,S,F,L,ho,hpr,hn,hv,hw⟩ := hc.2.2.2 p
  exact ⟨p.refine q,S,F,L,ho,hpr,hn,hv,hw,
    Rate.hits44 (g := YangMills.su2) C F L _ ho ht (hu q.per)⟩

/-- All the non-purity data are obtained before the remaining estimate. -/
theorem concrete_reduction :
    ∃ D : Family YangMills.su2.core, Context D ∧
      ∀ T : ℝ, SeedOften (wilsonFamily (g := YangMills.su2) D) (1/44) T →
        SelectedGap D (Real.log 1180 / (256*T)) := by
  obtain ⟨D,hD⟩ := context_exists
  exact ⟨D,hD,fun _ => selected_improved44 D hD⟩

#print improved
#print axioms improved
#print axioms improved44
#print axioms selected_improved44
#print axioms concrete_reduction
end YangMills.PurityGap.SU2
