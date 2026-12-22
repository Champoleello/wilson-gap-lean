import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

noncomputable section
namespace YangMills.PurityGap

variable {𝕜 V W : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

def nonzeroCompositionEigenspaceEquiv (F : V →ₗ[𝕜] W) (G : W →ₗ[𝕜] V)
    (r : 𝕜) (hr : r ≠ 0) :
    Module.End.eigenspace (G.comp F) r ≃ₗ[𝕜] Module.End.eigenspace (F.comp G) r := by
  let V₀ := Module.End.eigenspace (G.comp F) r
  let W₀ := Module.End.eigenspace (F.comp G) r
  let f : V₀ →ₗ[𝕜] W₀ := (F.comp V₀.subtype).codRestrict W₀ (fun x => by
    have hx := Module.End.mem_eigenspace_iff.mp x.property
    apply Module.End.mem_eigenspace_iff.mpr
    change F (G (F x)) = r • F x
    change G (F x) = r • (x : V) at hx
    rw [hx, map_smul])
  let g : W₀ →ₗ[𝕜] V₀ := (r⁻¹ • (G.comp W₀.subtype)).codRestrict V₀ (fun y => by
    have hy := Module.End.mem_eigenspace_iff.mp y.property
    apply Module.End.mem_eigenspace_iff.mpr
    change G (F (r⁻¹ • G y)) = r • (r⁻¹ • G y)
    change F (G y) = r • (y : W) at hy
    rw [map_smul, map_smul, hy, map_smul, smul_smul, smul_smul, inv_mul_cancel₀ hr, mul_inv_cancel₀ hr])
  apply LinearEquiv.ofLinear f g
  · ext y
    have hy := Module.End.mem_eigenspace_iff.mp y.property
    change F (r⁻¹ • G y) = (y : W)
    change F (G y) = r • (y : W) at hy
    rw [map_smul,hy,smul_smul,inv_mul_cancel₀ hr,one_smul]
  · ext x
    have hx := Module.End.mem_eigenspace_iff.mp x.property
    change r⁻¹ • G (F x) = (x : V)
    change G (F x) = r • (x : V) at hx
    rw [hx,smul_smul,inv_mul_cancel₀ hr,one_smul]

theorem nonzeroCompositionMultiplicity (F : V →ₗ[𝕜] W) (G : W →ₗ[𝕜] V)
    (r : 𝕜) (hr : r ≠ 0) :
    Module.finrank 𝕜 (Module.End.eigenspace (G.comp F) r) =
      Module.finrank 𝕜 (Module.End.eigenspace (F.comp G) r) :=
  (nonzeroCompositionEigenspaceEquiv F G r hr).finrank_eq

end YangMills.PurityGap
#print axioms YangMills.PurityGap.nonzeroCompositionEigenspaceEquiv
#print axioms YangMills.PurityGap.nonzeroCompositionMultiplicity
