import FundamentalSU2
import ConcreteSU2

/-! Concrete fundamental SU(2), using the construction and the same family's
two ordered limits. None of the existence statements asserts McircleAlong. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.EveryPhase YM.Extraction
open YangMills.PurityGap.NativeOSCutoff YangMills.PurityGap.Packet6
open YangMills.PurityGap.Packet5.ConditionalEndpoint
open YangMills.PurityGap.Packet5.NativeMcircleBudget
open scoped InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core) {S : Table C.book} {f : Order}

/-- Explicit specialization of both conclusions at the pinned group. -/
theorem everyPhase (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily (g := YangMills.su2) C) t₀) :
    let Δ := Real.log (63/32 : ℝ) / t₀
    0 < Δ ∧ (∀ i, (L.actors i).momentum.region (energyBand Δ) = 0) ∧
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (halfBand Δ) =
        (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum ∧
      (L.actors i).momentum.region (forbidden Δ) = 0 ∧
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (L.actors i).momentum.region (highBand Δ) x = x :=
  Fundamental.everyPhase C F L hMc

theorem gauge_eq : Fundamental.gauge = YangMills.su2 := rfl

/-- A single chosen family. The unit parameter fixes the blocking penalty,
not the Wilson coupling. Every requested order admits a refinement. -/
def Context : Prop :=
  C.path.levels.clock.kernel.penalty = 1 ∧ C.Makes ∧
  WilsonRegularity (wilsonFamily (g := YangMills.su2) C) ∧
  ∀ p : Order, ∃ (q : Order) (S : Table C.book) (F : Spec.Final C (p.refine q) S)
    (L : Almanac F),
    (Order.mk Sequence.full (p.refine q).per).Ordered C S ∧
    (∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
      (hierarchy (g := YangMills.su2) F Q).Properties (p.refine q).per) ∧
    Nonempty F.α.space.X ∧
    (∀ i, ‖(L.actors i).operators.vacuum‖ = 1) ∧
    (∀ i, (view (L.actors i)).Axioms)

/-- The hypothesis concerning partition functions is absent from this theorem. -/
theorem context_exists : ∃ C : Family YangMills.su2.core, Context C := by
  obtain ⟨D,h₁,h₂,h₃,h₄⟩ := YangMills.constructed.{0,0}
    YangMills.su2 YangMills.su2Simple 1 zero_lt_one
  refine ⟨D,h₁,h₂,h₃,fun p => ?_⟩
  obtain ⟨q,T,F,L,Q,_,_,hp,_,ho,_,_,_,_,hw,_⟩ := h₄ p
  exact ⟨q,T,F,L,ho,⟨Q,hp⟩,⟨F.α.atPoint⟩,fun i => (L.cores i).total.norm,hw⟩

/-- A selected, inhabited and normalized example, with the full ordered
mesh limit and an implication about this very same actor and family. -/
theorem example_at_full_order :
    ∃ (D : Family YangMills.su2.core) (q : Order) (T : Table D.book)
      (F : Spec.Final D (Order.full.refine q) T) (L : Almanac F),
      Context D ∧ (Order.mk Sequence.full (Order.full.refine q).per).Ordered D T ∧
      ‖(L.actors F.α.atPoint).operators.vacuum‖ = 1 ∧
      (∀ k p, 4 ∣ (D.side k p).val) ∧
      ∀ t₀ : ℝ, McircleAlong (wilsonFamily (g := YangMills.su2) D) t₀ →
        ∀ i, (L.actors i).momentum.region (energyBand (Real.log (63/32:ℝ) / t₀)) = 0 := by
  obtain ⟨D,hD⟩ := context_exists
  obtain ⟨q,T,F,L,ho,_,_,hn,_⟩ := hD.2.2.2 Order.full
  exact ⟨D,q,T,F,L,hD,ho,hn _,D.S.side_four,fun _ hMc => (everyPhase D F L hMc).2.1⟩

#print axioms YangMills.constructed
#print axioms YangMills.su2Simple
#print axioms gauge_eq
#print everyPhase
#print axioms everyPhase
#print axioms context_exists
#print axioms example_at_full_order
end YangMills.PurityGap.SU2
