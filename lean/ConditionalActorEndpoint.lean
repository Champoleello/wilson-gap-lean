import ConditionalEndpoint
import ActorEndpoint

noncomputable section
namespace YangMills.PurityGap.Packet5.ConditionalEndpoint
open YM YM.EveryPhase YangMills.PurityGap.Packet6
open YangMills.PurityGap.Packet5.NativeMcircleBudget
open scoped InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
variable {g : GaugeGroup} (C : Family g.core)

/-- Same-F/L conditional terminal: (M°) alone beyond the native context. -/
theorem everyActorEndpoint_of_mcircleAlong {S : Table C.book} {f : YM.Extraction.Order}
    (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily C) t₀) :
    let Δ := Real.log (63/32 : ℝ)/t₀
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (halfBand Δ) =
        (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum ∧
      (L.actors i).momentum.region (forbidden Δ) = 0 ∧
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (L.actors i).momentum.region (highBand Δ) x = x := by
  exact every_actor_endpoint L (rate_pos hMc.1) (everyActorOpenBand_of_mcircleAlong C F L hMc)

#print everyActorEndpoint_of_mcircleAlong
#print axioms everyActorEndpoint_of_mcircleAlong
end YangMills.PurityGap.Packet5.ConditionalEndpoint
