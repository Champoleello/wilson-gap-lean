import OperatorHS
noncomputable section
namespace YMThermalHS.Recovery
open scoped InnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem trace_smul (b : HilbertBasis ι ℂ E) (c : ℂ) (A : E →L[ℂ] E) :
    diagTrace b (c • A) = c * diagTrace b A := by
  simp only [diagTrace,ContinuousLinearMap.smul_apply,inner_smul_right,tsum_mul_left]

private theorem meanScale (S T : E →L[ℂ] E) (c : ℂ) (M w : ℕ) (hw : w≤M) :
    (c^w • S) * (c • T)^(M-w) = c^M • (S * T^(M-w)) := by
  rw [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_of_le hw]

private theorem gramScale (S T : E →L[ℂ] E) (d : ℝ) (M w : ℕ) (hw : 2*w≤M) :
    (((d:ℂ)^w) • S).adjoint * ((d:ℂ)^w • S) * ((d:ℂ) • T)^(M-2*w) =
      (d:ℂ)^M • (S.adjoint * S * T^(M-2*w)) := by
  rw [map_smulₛₗ,smul_pow]
  simp only [map_pow, Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  repeat rw [← pow_add]
  congr 1 <;> omega

/-- Divide three raw trace identities by the *same* positive rescaling and partition. -/
theorem normalizeThree (b : HilbertBasis ι ℂ E) (S T : E →L[ℂ] E) (lam Z : ℝ)
    (M w : ℕ) (fit : 2*w+2 ≤ M) (hp : 0 < lam) (hZ : 0 < Z) (m g : ℂ)
    (pRaw : (Z:ℂ) = diagTrace b (T^M))
    (mRaw : (Z:ℂ)*m = diagTrace b (S*T^(M-w)))
    (gRaw : (Z:ℂ)*g = diagTrace b (S.adjoint*S*T^(M-2*w))) :
    let R := ((lam⁻¹:ℝ):ℂ) • T
    let X := ((((lam^w)⁻¹:ℝ):ℂ)) • S
    let z := (diagTrace b (R^M)).re
    Z = lam^M * z ∧ m = diagTrace b (X * R^(M-w)) / (z:ℂ) ∧
      g = diagTrace b (X.adjoint * X * R^(M-2*w)) / (z:ℂ) := by
  dsimp only
  have hc : ((((lam^w)⁻¹:ℝ):ℂ)) = ((lam⁻¹:ℝ):ℂ)^w := by push_cast; simp
  rw [hc,meanScale _ _ _ _ _ (by omega),gramScale _ _ _ _ _ (by omega)]
  simp only [smul_pow,trace_smul,← pRaw,← mRaw,← gRaw]
  have cRe : (((lam⁻¹:ℝ):ℂ)^M * (Z:ℂ)).re = (lam⁻¹)^M*Z := by norm_cast
  rw [cRe]
  push_cast
  have hl : (lam:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hz : (Z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  constructor
  · rw [inv_pow]; field_simp [hp.ne']
  constructor <;> field_simp [hl,hz] <;> ring

#print axioms normalizeThree
end YMThermalHS.Recovery
