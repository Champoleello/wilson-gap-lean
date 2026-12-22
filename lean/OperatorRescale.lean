import SpectralStencil
noncomputable section
namespace YMThermalHS.SparseStencil
open scoped InnerProductSpace
set_option autoImplicit false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem scaleWord (A T : E →L[ℂ] E) (p : ℂ) (hp : star p = p)
    (w k cap : ℕ) (h : k ≤ cap) :
    p^(w+w+cap) • (star A * T^k * A * T^(cap-k)) =
      star (p^w • A) * (p • T)^k * (p^w • A) * (p • T)^(cap-k) := by
  simp only [star_smul, star_pow, hp, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

#print axioms scaleWord
end YMThermalHS.SparseStencil
