import SU2Endpoint
import CofinalEndpoint

/-! The volume sequence is selected from the good rows. The order used for
the mean is the *full* cutoff sequence supplied by the same construction. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.Extraction YM.EveryPhase Filter
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core)

/-- The target contains a genuine extraction and its actors, with a
nonempty phase space. It asserts a lower bound, not an occupied level. -/
def SelectedGap (Δ : ℝ) : Prop :=
  ∃ (f : Order) (S : Table C.book) (F : Spec.Final C f S) (L : Almanac F),
    (Order.mk Sequence.full f.per).Ordered C S ∧
    (∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
      (hierarchy (g := YangMills.su2) F Q).Properties f.per) ∧
    Nonempty F.α.space.X ∧ (∀ i, ‖(L.actors i).operators.vacuum‖ = 1) ∧
    (∀ i, (view (L.actors i)).Axioms) ∧ Gap (g := YangMills.su2) C L Δ

theorem select_of_often (hc : Context C) {T : ℝ}
    (h : SeedOften (wilsonFamily (g := YangMills.su2) C) (1/4097) T) :
    SelectedGap C (rate T) := by
  obtain ⟨ht,hp⟩ := h
  obtain ⟨u,hu⟩ := selectVolumes hp
  let p : Order := ⟨Sequence.full, u⟩
  obtain ⟨q,S,F,L,ho,hpr,hn,hv,hw⟩ := hc.2.2.2 p
  exact ⟨p.refine q,S,F,L,ho,hpr,hn,hv,hw,
    gap_of_hits (g := YangMills.su2) C F L _ ho ht (hu q.per)⟩

theorem select_of_certificate (hc : Context C) {T s : ℝ} {n : ℕ}
    (cert : Certificate s n)
    (h : SeedOften (wilsonFamily (g := YangMills.su2) C) s T) :
    SelectedGap C (rate (2^n*T)) :=
  select_of_often C hc (amplifyOften _ cert
    (beta_nonneg (g := YangMills.su2) C hc.2.1) h)

/-- The family is chosen before, and independently of, the bound.
This does not prove that the displayed antecedent holds. -/
theorem exists_family_with_reduction :
    ∃ D : Family YangMills.su2.core, Context D ∧
      ∀ T : ℝ, SeedOften (wilsonFamily (g := YangMills.su2) D) (1/44) T →
        SelectedGap D (Real.log (63/32:ℝ) / (256*T)) := by
  obtain ⟨D,hD⟩ := context_exists
  refine ⟨D,hD,fun T h => ?_⟩
  simpa only [rate, show (2:ℝ)^8 = 256 by norm_num] using
    select_of_certificate D hD cert44 h

/-- Uniform input on all sufficiently large rows keeps the given F and L. -/
theorem everyPhase44 {S : Table C.book} {f : Order}
    (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily (g := YangMills.su2) C) (1/44) T) :
    Gap (g := YangMills.su2) C L (Real.log (63/32:ℝ) / (256*T)) := by
  simpa only [rate, show (2:ℝ)^8 = 256 by norm_num] using
    gap_of_certificate (g := YangMills.su2) C F L cert44 h

#print axioms select_of_often
#print axioms select_of_certificate
#print exists_family_with_reduction
#print axioms exists_family_with_reduction
#print axioms everyPhase44
end YangMills.PurityGap.SU2
