import ConditionalActorEndpoint
import YM.Next.FOUNDATIONS.SU2

/-! A short import route to the concrete conditional theorem. The group is
the one in the public ConcreteSU2.lean at the pinned revision. The full
route proves definitional equality and constructs the non-purity data. -/
noncomputable section
namespace YangMills.PurityGap.Fundamental
open YM YM.EveryPhase YM.Extraction
open YangMills.PurityGap.NativeOSCutoff YangMills.PurityGap.Packet6
open YangMills.PurityGap.Packet5.ConditionalEndpoint
open YangMills.PurityGap.Packet5.NativeMcircleBudget
open scoped InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
/-- Matrix group det = 1 inside U(2), in its fundamental representation. -/
def gauge : GaugeGroup :=
  let G := YM.Next.Foundations.SUtwo
  ⟨G.n,G.imageGroup,G.closed_imageGroup,G.lie,fun _ => Iff.rfl⟩

variable (C : Family gauge.core) {S : Table C.book} {f : Order}

/-- Explicit specialization of both conclusions at the pinned group. -/
theorem everyPhase (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily (g := gauge) C) t₀) :
    let Δ := Real.log (63/32 : ℝ) / t₀
    0 < Δ ∧ (∀ i, (L.actors i).momentum.region (energyBand Δ) = 0) ∧
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (halfBand Δ) =
        (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum ∧
      (L.actors i).momentum.region (forbidden Δ) = 0 ∧
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (L.actors i).momentum.region (highBand Δ) x = x :=
  ⟨rate_pos hMc.1, everyActorOpenBand_of_mcircleAlong (g := gauge) C F L hMc,
    everyActorEndpoint_of_mcircleAlong (g := gauge) C F L hMc⟩

#print axioms everyPhase
end YangMills.PurityGap.Fundamental
