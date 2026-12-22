import SpectralStencil
import Mathlib.Analysis.SpecialFunctions.Exp
open scoped BigOperators InnerProductSpace
noncomputable section
namespace YMThermalHS.SparseStencil
open Function
set_option autoImplicit false
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- At fixed D,V, the trace budget gives the needed spectral cutoff in the very
same basis. The proof raises to the integer V (avoids defining fractional powers). -/
theorem band_of_diag_tail (b : HilbertBasis I ℂ E) (o : I) (R : E →L[ℂ] E) (r : I → ℝ)
    (eig : ∀ i, R (b i) = (r i : ℂ) • b i) (hr : ∀ i, r i ∈ Set.Icc 0 1) (ho : r o = 1)
    (hs : Summable (fun i => r i^2)) (D V d : ℕ) (hV : 0 < V) (hM : 2 ≤ D*V) (Δ : ℝ)
    (htrace : (YMThermalHS.diagTrace b (R^(D*V))).re-1 ≤ Real.exp (-Δ*(V:ℝ))/4096) :
    ∀ i, i ≠ o → r i^(d*D) ≤ Real.exp (-Δ*(d:ℝ)) := by
  classical
  have hsum : Summable (fun i => r i ^ (D*V)) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (hr i).1 _)
      (fun i => pow_le_pow_of_le_one (hr i).1 (hr i).2 hM) hs
  have hz : YMThermalHS.diagTrace b (R^(D*V)) = ((∑' i, r i^(D*V) : ℝ) : ℂ) := by
    rw [YMThermalHS.diagTrace, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    rw [YMThermalHS.pow_on_basis R b r eig, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (b.orthonormal.norm_eq_one i), mul_one]
  rw [hz, Complex.ofReal_re] at htrace
  intro i hi
  have htwo := hsum.sum_le_tsum ({i,o} : Finset I) (fun j _ => pow_nonneg (hr j).1 _)
  simp [hi,ho] at htwo
  have hle : r i^(D*V) ≤ Real.exp (-Δ*(V:ℝ)) := by linarith [Real.exp_pos (-Δ*(V:ℝ))]
  have hpow : (r i^(d*D))^V ≤ Real.exp (-Δ*(d:ℝ))^V := calc
    (r i^(d*D))^V = (r i^(D*V))^d := by simp only [← pow_mul]; ring_nf
    _ ≤ Real.exp (-Δ*(V:ℝ))^d := pow_le_pow_left₀ (pow_nonneg (hr i).1 _) hle _
    _ = Real.exp (-Δ*(d:ℝ))^V := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
  by_contra! hbad
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hbad (Real.exp_pos _).le hV.ne')

#print axioms band_of_diag_tail
end YMThermalHS.SparseStencil
