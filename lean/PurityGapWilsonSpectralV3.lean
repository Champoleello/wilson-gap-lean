import PurityGapWilsonOperatorCompactV4
import CompactTraceConvergence

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]

def wilsonTruncData (N : ℕ) : PositiveSpectralData (wilsonTruncOp (L := L) β haar N) :=
  compactSpectralData _ (wilsonTruncOp_compact β haar N)
    (wilsonTruncOp_symmetric β haar N) (wilsonTruncOp_positive β haar N)

def wilsonTransferData : PositiveSpectralData (wilsonTransferOp (L := L) β hβ haar) :=
  compactSpectralData _ (wilsonTransferOp_compact β haar hβ)
    (wilsonTransferOp_symmetric β haar hβ) (wilsonTransferOp_pos β haar hβ)

theorem wilsonCompactMonotoneSpectralTrace (P : ℕ) (hP : 2 ≤ P) :
    (∀ k, Monotone (fun n => (wilsonTruncData (L := L) β haar n).value k) ∧
      Tendsto (fun n => (wilsonTruncData (L := L) β haar n).value k) atTop
        (𝓝 ((wilsonTransferData (L := L) β hβ haar).value k))) ∧
    Monotone (fun n => ∑' k, (ENNReal.ofReal ((wilsonTruncData (L := L) β haar n).value k))^P) ∧
    Tendsto (fun n => ∑' k, (ENNReal.ofReal ((wilsonTruncData (L := L) β haar n).value k))^P) atTop
      (𝓝 (∑' k, (ENNReal.ofReal ((wilsonTransferData (L := L) β hβ haar).value k))^P)) := by
  let A := wilsonTruncOp (L := L) β haar
  let T := wilsonTransferOp (L := L) β hβ haar
  let δ : ℕ → ℝ := fun n => ‖T - A n‖
  have ht : Tendsto A atTop (𝓝 T) := wilsonTransferOp_tendsto (L := L) β hβ haar
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, δ] using
      (tendsto_const_nhds.sub ht (a := T)).norm
  have hm (n m : ℕ) (h : n ≤ m) (x : WilsonHilbert g L haar) :
      inner ℝ x (A n x) ≤ inner ℝ x (A m x) := by
    have hh := wilsonTruncOp_form_order β haar n m h x
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hh
    exact sub_nonneg.mp hh
  have hu (n : ℕ) (x : WilsonHilbert g L haar) :
      inner ℝ x (A n x) ≤ inner ℝ x (T x) := by
    have hh := wilsonTransferOp_form_order β hβ haar n x
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hh
    exact sub_nonneg.mp hh
  have hl (n : ℕ) (x : WilsonHilbert g L haar) :
      inner ℝ x (T x) ≤ inner ℝ x (A n x) + δ n * ‖x‖^2 := by
    let D : WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar := T - A n
    have hb : inner ℝ x (D x) ≤ δ n * ‖x‖^2 := calc
      _ ≤ ‖x‖ * ‖D x‖ := real_inner_le_norm x (D x)
      _ ≤ ‖x‖ * (‖D‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg x)
      _ = _ := by unfold D δ; ring
    change inner ℝ x ((T - A n) x) ≤ _ at hb
    rw [ContinuousLinearMap.sub_apply, inner_sub_right] at hb
    linarith
  exact compactMonotoneSpectralTrace A T (wilsonTruncOp_compact β haar)
    (wilsonTruncOp_symmetric β haar) (wilsonTruncOp_positive β haar)
    (wilsonTransferOp_compact β haar hβ) (wilsonTransferOp_symmetric β haar hβ)
    (wilsonTransferOp_pos β haar hβ) δ (fun _ => norm_nonneg _) hδ hm hu hl P hP
end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonCompactMonotoneSpectralTrace
