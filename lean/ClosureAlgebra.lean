import MinimalCutTrace
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open scoped InnerProductSpace
set_option autoImplicit false

theorem scalarNormalize (Z : ℝ) (hz : 0 < Z) (s δ : ℂ)
    (h : (Z : ℂ) * s = δ) : s = Z⁻¹ • δ := by
  rw [Complex.real_smul,Complex.ofReal_inv,← h,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne'),one_mul]

theorem mergeLastPowerTyped {A : Type*} [Monoid A] (F T H : A) (k t : ℕ) :
    threeFactorWord F T H k t * T ^ 2 = threeFactorWord F T H k (t+2) := by
  simp only [threeFactorWord,pow_add,mul_assoc]

theorem transportDiagonal {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (A B U : E →L[ℂ] E)
    (h : A*B = U) :
    (fun i => ⟪b i, A (B (b i))⟫_ℂ) = (fun i => ⟪b i, U (b i)⟫_ℂ) := by
  funext i
  exact congrArg (fun x : E => ⟪b i,x⟫_ℂ) (DFunLike.congr_fun h (b i))

#print axioms scalarNormalize
#print axioms mergeLastPowerTyped
#print axioms transportDiagonal
end YangMills.PurityGap.Packet4.OrderedWord
