import ThermalHS
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open scoped InnerProductSpace
namespace YMThermalHS
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Basis diagonal as used by the finite Wilson endpoint. -/
def diagTrace (b : HilbertBasis ι ℂ V) (T : V →L[ℂ] V) : ℂ := ∑' i, ⟪b i,T (b i)⟫_ℂ

omit [CompleteSpace V] in
theorem pow_on_basis (R : V →L[ℂ] V) (b : HilbertBasis ι ℂ V) (r : ι → ℝ)
    (eig : ∀ i, R (b i) = (r i : ℂ) • b i) (k : ℕ) (i : ι) :
    (R^k) (b i) = ((r i ^ k : ℝ) : ℂ) • b i := by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [pow_succ', mul_apply_eq_comp, IH, map_smul, eig, smul_smul, pow_succ,
      Complex.ofReal_mul]

theorem operatorProjection (b : HilbertBasis ι ℂ V) (o : ι) (R X : V →L[ℂ] V)
    (r : ι → ℝ) (eig : ∀ i, R (b i) = (r i : ℂ) • b i)
    (hr : ∀ i, r i ∈ Set.Icc 0 1) (ho : r o = 1)
    (hsq : Summable (fun i => r i ^ 2)) (M w : ℕ) (fit : 2*w+2 ≤ M) :
    let z := (diagTrace b (R ^ M)).re
    let m := diagTrace b (X * R^(M-w)) / (z : ℂ)
    let G := (diagTrace b (X.adjoint * X * R^(M-2*w))).re / z
    ‖m - ⟪b o,X (b o)⟫_ℂ‖ ^ 2 ≤ (z-1) * (G - ‖m‖ ^ 2) := by
  let q := M-2*w
  have hM : q+2*w=M := by dsimp [q]; omega
  have hw : q+w=M-w := by dsimp [q]; omega
  have hsum {k : ℕ} (hk : 2 ≤ k) : Summable (fun i => r i ^ k) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (hr i).1 _)
      (fun i => pow_le_pow_of_le_one (hr i).1 (hr i).2 hk) hsq
  have hg : Summable (fun i => r i ^ q * ‖X (b i)‖ ^ 2) := by
    have hq : 2 ≤ q := by dsimp [q]; omega
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (hr i).1 _) (sq_nonneg _))
      (fun i => ?_) ((hsum hq).mul_right (‖X‖ ^ 2))
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hr i).1 _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [b.orthonormal.norm_eq_one i] using X.le_opNorm (b i)
  have zdiag : diagTrace b (R ^ M) = ((∑' i, r i ^ M : ℝ) : ℂ) := by
    rw [diagTrace, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    rw [pow_on_basis R b r eig, inner_smul_right, inner_self_eq_one_of_norm_eq_one
      (b.orthonormal.norm_eq_one i), mul_one]
  have mdiag : diagTrace b (X * R^(M-w)) =
      ∑' i, ((r i ^ (M-w) : ℝ) : ℂ) * ⟪b i,X (b i)⟫_ℂ := by
    apply tsum_congr; intro i
    rw [mul_apply_eq_comp, pow_on_basis R b r eig, map_smul, inner_smul_right]
  have gdiag : diagTrace b (X.adjoint * X * R^(M-2*w)) =
      ((∑' i, r i ^ q * ‖X (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagTrace, Complex.ofReal_tsum]
    apply tsum_congr; intro i
    rw [mul_apply_eq_comp, pow_on_basis R b r eig, map_smul, inner_smul_right,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_mul, Complex.ofReal_pow]
    simp only [Complex.ofReal_pow]
    rfl
  simpa only [zdiag, mdiag, gdiag, Complex.ofReal_re, hM, hw] using spectral b o X r
    (fun i => (hr i).1) ho q w (hsum (by omega)) hg
#print axioms operatorProjection
end YMThermalHS
