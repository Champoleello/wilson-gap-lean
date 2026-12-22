import PurityGapWilsonOperatorLimitV7
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem rankOne_finiteSum_compact {I : Type*} (s : Finset I) (φ : I → H) :
    IsCompactOperator (∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i) : H →L[ℝ] H) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change IsCompactOperator (0 : H → H)
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hc : IsCompactOperator (InnerProductSpace.rankOne ℝ (φ i) (φ i)) := by
      rw [InnerProductSpace.rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (φ i))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ (φ i))
    exact hc.add ih

theorem rankOne_finiteSum_symmetric {I : Type*} (s : Finset I) (φ : I → H) :
    (∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)).IsSymmetric := by
  classical
  intro x y
  change inner ℝ ((∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)) x) y =
    inner ℝ x ((∑ i ∈ s, InnerProductSpace.rankOne ℝ (φ i) (φ i)) y)
  simp only [ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => InnerProductSpace.isSymmetric_rankOne_self (φ i) x y
end

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem wilsonTruncOp_compact (N : ℕ) :
    IsCompactOperator (wilsonTruncOp (L := L) β haar N) :=
  rankOne_finiteSum_compact (wilsonFeatureSet g L N) (wilsonFeatureLp β haar)

theorem wilsonTruncOp_symmetric (N : ℕ) :
    (wilsonTruncOp (L := L) β haar N).IsSymmetric :=
  rankOne_finiteSum_symmetric (wilsonFeatureSet g L N) (wilsonFeatureLp β haar)

variable (hβ : 0 ≤ β) [haar.IsMulLeftInvariant]
include hβ

theorem wilsonTransferOp_compact :
    IsCompactOperator (wilsonTransferOp (L := L) β hβ haar) :=
  isCompactOperator_of_tendsto (wilsonTransferOp_tendsto (L := L) β hβ haar)
    (Eventually.of_forall (wilsonTruncOp_compact (L := L) β haar))

theorem wilsonTransferOp_symmetric :
    (wilsonTransferOp (L := L) β hβ haar).IsSymmetric := by
  intro x y
  let Tn := wilsonTruncOp (L := L) β haar
  let T := wilsonTransferOp (L := L) β hβ haar
  have ht := wilsonTransferOp_tendsto (L := L) β hβ haar
  have hx : Tendsto (fun n => Tn n x) atTop (𝓝 (T x)) :=
    ((continuous_id.clm_apply continuous_const : Continuous (fun A : WilsonHilbert g L haar →L[ℝ]
        WilsonHilbert g L haar => A x)).tendsto T).comp ht
  have hy : Tendsto (fun n => Tn n y) atTop (𝓝 (T y)) :=
    ((continuous_id.clm_apply continuous_const : Continuous (fun A : WilsonHilbert g L haar →L[ℝ]
        WilsonHilbert g L haar => A y)).tendsto T).comp ht
  exact tendsto_nhds_unique
    (hx.inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner hy).congr fun n => (wilsonTruncOp_symmetric β haar n x y).symm)

theorem wilsonTransferOp_pos (x : WilsonHilbert g L haar) :
    0 ≤ inner ℝ x (wilsonTransferOp β hβ haar x) := by
  have h := wilsonTransferOp_form_order β hβ haar 0 x
  have h' := wilsonTruncOp_positive β haar 0 x
  rw [ContinuousLinearMap.sub_apply, inner_sub_right] at h
  linarith

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonTruncOp_compact
#print axioms YangMills.PurityGap.wilsonTransferOp_compact
#print axioms YangMills.PurityGap.wilsonTransferOp_symmetric
#print axioms YangMills.PurityGap.wilsonTransferOp_pos
