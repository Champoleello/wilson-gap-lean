import ContractTrace
import ContractZ
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory PhysicalDiagonal MarkedGauge YM.Lattice
open scoped Matrix.Norms.Frobenius InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linkProb linkLeft linkRight

theorem externalNormalized {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β) (k t : ℕ)
    (b : HilbertBasis ι ℂ (gaugeSector (L := n.val) g.core.probHaar))
    (hU : ExternalRow g F H β k t * (ExternalTransfer g n β)^2 = ExternalWord g F H β k t)
    (s : ℂ) (hcycle : (YM.Wilson.partition g.core n β : ℂ)*s = CableCycle g F H β k t) :
    let U := ExternalWord g F H β k t
    Summable (fun i => ‖⟪b i,U (b i)⟫_ℂ‖) ∧
      s = (TorusZ g n β)⁻¹ • (∑' i, ⟪b i,U (b i)⟫_ℂ) := by
  have h := externalRawTrace (g := g) (a := a) (n := n) F H β hβ k t b hU
  exact ⟨h.1,normalizeNativeCable g n β s _ (hcycle.trans h.2)⟩
#print axioms externalNormalized
end YangMills.PurityGap.Packet4.OrderedWord
