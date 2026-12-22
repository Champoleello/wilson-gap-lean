import OperatorHS
noncomputable section
namespace YMThermalHS
open scoped InnerProductSpace
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option maxHeartbeats 500000
theorem unnormalizedVariance (U H : V) :
    ‖⟪U,H⟫_ℂ / ((‖U‖^2:ℝ):ℂ)‖^2 ≤ ‖H‖^2 / ‖U‖^2 := by
  by_cases hu : U = 0
  · simp [hu]
  · have hn := norm_pos_iff.mpr hu
    have hz : 0 < ‖U‖ ^ 2 := pow_pos hn 2
    have hC := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) U H) 2
    rw [mul_pow] at hC
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.le,div_pow]
    apply (div_le_div_iff₀ (pow_pos hz 2) hz).2
    calc
      _ ≤ (‖U‖^2 * ‖H‖^2) * ‖U‖^2 := mul_le_mul_of_nonneg_right hC hz.le
      _ = _ := by ring

theorem spectralVariance (b : HilbertBasis ι ℂ V) (X : V →L[ℂ] V)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (q w : ℕ)
    (hz : Summable (fun i => r i ^ (q+2*w)))
    (hg : Summable (fun i => r i ^ q * ‖X (b i)‖ ^ 2)) :
    let z := ∑' i, r i ^ (q+2*w)
    let m := (∑' i, ((r i ^ (q+w) : ℝ) : ℂ) * ⟪b i,X (b i)⟫_ℂ) / (z : ℂ)
    let G := (∑' i, r i ^ q * ‖X (b i)‖ ^ 2) / z
    ‖m‖^2 ≤ G := by
  classical
  let t := fun i => Real.sqrt (r i ^ q)
  let s := fun i => t i * r i ^ w
  have ht : ∀ i, t i ^ 2 = r i ^ q := fun i => Real.sq_sqrt (pow_nonneg (hr i) _)
  have hs (i) : s i ^ 2 = r i ^ (q+2*w) := by
    simp only [s, mul_pow, ht, pow_add, mul_comm 2 w, pow_mul]
  have hst (i) : s i * t i = r i ^ (q+w) := by
    rw [pow_add, ← ht]; dsimp [s]; ring
  have hbs (i) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hss : Summable (fun i => s i ^ 2 * ‖b i‖ ^ 2) := by simpa only [hs,hbs,one_pow,mul_one] using hz
  have htt : Summable (fun i => t i ^ 2 * ‖X (b i)‖ ^ 2) := by simpa only [ht] using hg
  let U := col s b hss
  let H := col t (fun i => X (b i)) htt
  have hU2 : ‖U‖ ^ 2 = ∑' i, r i ^ (q+2*w) := by
    simpa only [U, hs,hbs,one_pow,mul_one] using col_sq s b hss
  have hH2 : ‖H‖ ^ 2 = ∑' i, r i ^ q * ‖X (b i)‖ ^ 2 := by
    simpa only [H,ht] using col_sq t (fun i => X (b i)) htt
  have hUH : ⟪U,H⟫_ℂ = ∑' i, ((r i ^ (q+w) : ℝ) : ℂ) * ⟪b i,X (b i)⟫_ℂ := by
    simpa only [U,H,hst] using col_inner s t b (fun i => X (b i)) hss htt
  simpa only [hU2,hH2,hUH] using unnormalizedVariance U H

variable [CompleteSpace V]
theorem operatorVariance (b : HilbertBasis ι ℂ V) (R X : V →L[ℂ] V)
    (r : ι → ℝ) (eig : ∀ i, R (b i) = (r i : ℂ) • b i)
    (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (hsq : Summable (fun i => r i ^ 2)) (M w : ℕ) (fit : 2*w+2 ≤ M) :
    let z := (diagTrace b (R ^ M)).re
    let m := diagTrace b (X * R^(M-w)) / (z : ℂ)
    let G := (diagTrace b (X.adjoint * X * R^(M-2*w))).re / z
    ‖m‖^2 ≤ G := by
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
  simpa only [zdiag, mdiag, gdiag, Complex.ofReal_re, hM, hw] using spectralVariance b X r
    (fun i => (hr i).1) q w (hsum (by omega)) hg
#print axioms operatorVariance
end YMThermalHS
