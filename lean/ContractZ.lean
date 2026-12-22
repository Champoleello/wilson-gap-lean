import ClosureAlgebra

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory YM.Lattice
open scoped Matrix.Norms.Frobenius InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false

def TorusZ (g : GaugeGroup) (n : Side) (β : ℝ) : ℝ :=
  rectangularWilsonPartition g n.val n.val β g.core.probHaar

theorem torusZ_id (g : GaugeGroup) (n : Side) (β : ℝ) :
    TorusZ g n β = YM.Wilson.partition g.core n β := samePartition g n β

theorem torusZ_pos (g : GaugeGroup) (n : Side) (β : ℝ) : 0 < TorusZ g n β :=
  (congrArg (fun z : ℝ => 0 < z) (torusZ_id g n β)).mpr (YM.Wilson.partition_pos β)

-- No change of partition underneath a trace or a kernel.
theorem normalizeNativeCable (g : GaugeGroup) (n : Side) (β : ℝ) (s d : ℂ)
    (h : (YM.Wilson.partition g.core n β : ℂ) * s = d) :
    s = (TorusZ g n β)⁻¹ • d :=
  scalarNormalize _ (torusZ_pos g n β) _ _
    ((congrArg (fun z : ℝ => (z : ℂ)*s) (torusZ_id g n β)).trans h)

#print axioms torusZ_id
#print axioms torusZ_pos
#print axioms normalizeNativeCable
end YangMills.PurityGap.Packet4.OrderedWord
