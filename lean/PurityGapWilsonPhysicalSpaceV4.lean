import PurityGapWilsonPhysicalKernelV3
import PurityGapWilsonOperatorCompactV4
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

theorem measurePreserving_wilsonGauge (J : Spatial L → g.image) :
    MeasurePreserving (temporalTranslate J)
      (wilsonSpatialHaar haar) (wilsonSpatialHaar haar) := by
  classical
  let ψ (i : Spatial L × Fin 3) (a : g.image) :=
    J i.1 * a * (J (i.1 + Pi.single i.2 1))⁻¹
  have hp (i : Spatial L × Fin 3) : MeasurePreserving (ψ i) haar haar :=
    (measurePreserving_mul_right haar (J (i.1 + Pi.single i.2 1))⁻¹).comp
      (measurePreserving_mul_left haar (J i.1))
  have hm : Measurable (temporalTranslate (g := g) J) :=
    measurable_pi_lambda _ fun i => (hp i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  unfold wilsonSpatialHaar
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have he : temporalTranslate J ⁻¹' (univ.pi S) = univ.pi (fun i => ψ i ⁻¹' S i) := by
    ext A
    simp [temporalTranslate, ψ]
  rw [he, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (hp i).measure_preimage (hS i).nullMeasurableSet

def wilsonGaugePullback (J : Spatial L → g.image) :
    WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar :=
  (Lp.compMeasurePreservingₗᵢ ℝ (temporalTranslate J)
    (measurePreserving_wilsonGauge haar J)).toContinuousLinearMap

def wilsonGaussSubspace : Submodule ℝ (WilsonHilbert g L haar) :=
  ⨅ J : Spatial L → g.image,
    LinearMap.ker (wilsonGaugePullback haar J - ContinuousLinearMap.id ℝ _).toLinearMap

theorem mem_wilsonGaussSubspace_iff (f : WilsonHilbert g L haar) :
    f ∈ wilsonGaussSubspace haar ↔ ∀ J : Spatial L → g.image, wilsonGaugePullback haar J f = f := by
  classical
  simp [wilsonGaussSubspace, LinearMap.mem_ker, sub_eq_zero]

theorem isClosed_wilsonGaussSubspace :
    IsClosed (wilsonGaussSubspace (L := L) haar : Set (WilsonHilbert g L haar)) := by
  unfold wilsonGaussSubspace
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun J =>
    (wilsonGaugePullback haar J - ContinuousLinearMap.id ℝ _).isClosed_ker

variable (β : ℝ) (hβ : 0 ≤ β)

theorem wilsonTransferOp_mem_Gauss (f : WilsonHilbert g L haar) :
    wilsonTransferOp β hβ haar f ∈ wilsonGaussSubspace haar := by
  rw [mem_wilsonGaussSubspace_iff]
  intro J
  apply Lp.ext
  let Tf := wilsonTransferOp β hβ haar f
  let R : WilsonSlice g L → ℝ :=
    fun A => ∫ B, publicWilsonKernel β haar A B * f B ∂(wilsonSpatialHaar haar)
  have he : (fun A => Tf A) =ᵐ[wilsonSpatialHaar haar] R := wilsonTransferOp_rep β hβ haar f
  have hc := (measurePreserving_wilsonGauge haar J).quasiMeasurePreserving.ae_eq_comp he
  have hp := Lp.coeFn_compMeasurePreserving Tf (measurePreserving_wilsonGauge haar J)
  filter_upwards [hp, hc, he] with A hA hB hC
  change _ = (Tf : WilsonSlice g L → ℝ) A
  change wilsonGaugePullback haar J Tf A = Tf (temporalTranslate J A) at hA
  change Tf (temporalTranslate J A) = R (temporalTranslate J A) at hB
  rw [hA, hB, hC]
  simp_rw [R, publicWilsonKernel_gauge_left β haar J A]

def wilsonPhysicalTransfer :
    (wilsonGaussSubspace (L := L) haar) →L[ℝ] wilsonGaussSubspace (L := L) haar :=
  (wilsonTransferOp β hβ haar).restrict fun f _ => wilsonTransferOp_mem_Gauss haar β hβ f

theorem wilsonEigen_mem_Gauss (r : ℝ) (hr : r ≠ 0) (f : WilsonHilbert g L haar)
    (hf : wilsonTransferOp β hβ haar f = r • f) :
    f ∈ wilsonGaussSubspace haar := by
  have hg := (wilsonGaussSubspace haar).smul_mem r⁻¹ (wilsonTransferOp_mem_Gauss haar β hβ f)
  rw [hf, smul_smul, inv_mul_cancel₀ hr, one_smul] at hg
  exact hg

def wilsonPhysicalEigenEquiv (r : ℝ) (hr : r ≠ 0) :
    Module.End.eigenspace (wilsonTransferOp (L := L) β hβ haar).toLinearMap r ≃ₗ[ℝ]
      Module.End.eigenspace (wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r where
  toFun x := ⟨⟨x.val, wilsonEigen_mem_Gauss haar β hβ r hr x.val
    (Module.End.mem_eigenspace_iff.mp x.property)⟩, by
      apply Module.End.mem_eigenspace_iff.mpr
      apply Subtype.ext
      exact Module.End.mem_eigenspace_iff.mp x.property⟩
  invFun x := ⟨x.val.val, by
    apply Module.End.mem_eigenspace_iff.mpr
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp x.property)⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext (Subtype.ext rfl)
  map_add' x y := Subtype.ext (Subtype.ext rfl)
  map_smul' c x := Subtype.ext (Subtype.ext rfl)

theorem wilsonPhysicalEigen_finrank (r : ℝ) (hr : r ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (wilsonTransferOp (L := L) β hβ haar).toLinearMap r) =
      Module.finrank ℝ (Module.End.eigenspace (wilsonPhysicalTransfer (L := L) haar β hβ).toLinearMap r) :=
  (wilsonPhysicalEigenEquiv (L := L) haar β hβ r hr).finrank_eq

theorem wilsonPhysicalTransfer_compact :
    IsCompactOperator (wilsonPhysicalTransfer (L := L) haar β hβ) :=
  (wilsonTransferOp_compact (L := L) β haar hβ).restrict
    (fun f _ => wilsonTransferOp_mem_Gauss haar β hβ f)
    (isClosed_wilsonGaussSubspace haar)

theorem wilsonPhysicalTransfer_symmetric :
    (wilsonPhysicalTransfer (L := L) haar β hβ).IsSymmetric :=
  fun x y => wilsonTransferOp_symmetric β haar hβ x.val y.val

theorem wilsonPhysicalTransfer_pos (x : wilsonGaussSubspace (L := L) haar) :
    0 ≤ inner ℝ x (wilsonPhysicalTransfer haar β hβ x) :=
  wilsonTransferOp_pos β haar hβ x.val

end
end YangMills.PurityGap
#print axioms YangMills.PurityGap.isClosed_wilsonGaussSubspace
#print axioms YangMills.PurityGap.wilsonTransferOp_mem_Gauss
#print axioms YangMills.PurityGap.wilsonEigen_mem_Gauss
#print axioms YangMills.PurityGap.wilsonPhysicalEigenEquiv
#print axioms YangMills.PurityGap.wilsonPhysicalEigen_finrank

#print axioms YangMills.PurityGap.wilsonPhysicalTransfer_compact
#print axioms YangMills.PurityGap.wilsonPhysicalTransfer_symmetric
#print axioms YangMills.PurityGap.wilsonPhysicalTransfer_pos

