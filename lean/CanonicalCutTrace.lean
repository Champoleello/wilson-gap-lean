import WilsonCycleDiagonal
import MarkIntegrableSpecialization

noncomputable section
open MeasureTheory
namespace YangMills
open PurityGap
set_option maxHeartbeats 6000000
/-- Normalized canonical moment as a sum of complex diagonal traces.
A common clean pair is required only for monomials actually appearing in the polynomial. -/
theorem canonicalMomentCutTrace {g : GaugeGroup} (F : YM.Family g.core)
    (N p : ℕ) {n : ℕ} (ts : Fin n → F.book.Token) (x : Fin n → Site (F.side N p))
    {ι : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := (F.side N p).val) g.core.probHaar)))
    (c : ZMod (F.side N p).val) (hM : 3 ≤ (F.side N p).val) (hβ : 0 ≤ F.beta N p) :
    let l := F.side N p
    let P := canonicalCyclePolynomial F N p ts
    let loc := fun j => (canonicalMarkLink F N p ts x j).1.2
    let read := canonicalMarkRead F N p ts x
    let μ := wilsonSpatialHaar (L := l.val) g.core.probHaar
    let β := F.beta N p
    let Z := rectangularWilsonPartition g l.val l.val β g.core.probHaar
    let K := fun m t => complexMarkedKernel β g.core.probHaar (ribbonMonomial loc read m t)
    let J := fun z : WilsonSlice g l.val × WilsonSlice g l.val => (publicWilsonKernel β g.core.probHaar z.1 z.2 : ℂ)
    (∀ m ∈ P.support, ∀ j ∈ m.support, loc j ≠ c ∧ loc j ≠ c+1) →
    (wilsonFamily F).finiteMoment N p ts x =
      Z⁻¹ • (∑ m ∈ P.support, P.coeff m *
        markedDiagonal μ e (cutRowOperator μ (restRibbonKernel μ (K m) c hM (fun _ => 1)))
          (cutRowOperator μ (markedConvolution μ J J))) := by
  dsimp only
  intro hc
  let l := F.side N p
  let β := F.beta N p
  let haar : Measure g.image := g.core.probHaar
  letI : @IsProbabilityMeasure g.image inferInstance haar := (wilsonFamily F).probability
  letI : @Measure.IsHaarMeasure g.image _ _ _ haar := (wilsonFamily F).invariantHaar
  let P := canonicalCyclePolynomial F N p ts
  let loc := fun j => (canonicalMarkLink F N p ts x j).1.2
  let read := canonicalMarkRead F N p ts x
  have hr := canonicalMarkContinuous F N p ts x
  have hz : 0 < rectangularWilsonPartition g l.val l.val β haar := by
    rw [public_partition_exact g l β haar]
    simp_rw [energy_eq]
    exact YM.Wilson.partition_pos (G := g.core) (n := l) β
  have hh := canonicalWilsonMomentCycle F N p ts x hz (publicWilsonDensityMeasurable l β)
    (fun m _ => markedProductIntegrable β haar loc read hr m)
  refine hh.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  exact cleanWilsonCycleDiagonal β hβ haar e _ (markedMonomialCont β haar loc read hr m) c hM
    (fun _ => 1) (wilsonRibbonMonomialClean β haar loc read m c (fun j hj => (hc m hm j hj).1))
    (wilsonRibbonMonomialClean β haar loc read m (c+1) (fun j hj => (hc m hm j hj).2))

#print axioms canonicalMomentCutTrace
end YangMills
