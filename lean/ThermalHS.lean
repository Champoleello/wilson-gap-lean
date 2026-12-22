import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
noncomputable section
open scoped InnerProductSpace
namespace YMThermalHS
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- E,H are the normalized columns. K is the vacuum projection times √z. -/
theorem projection (E H K : V) (hz : ℝ) (hK : ‖K‖ ^ 2 = hz)
    (hE : ‖E‖ = 1) (hone : ⟪K,E⟫_ℂ = 1) :
    ‖⟪E,H⟫_ℂ - ⟪K,H⟫_ℂ‖ ^ 2 ≤ (hz - 1) * (‖H‖ ^ 2 - ‖⟪E,H⟫_ℂ‖ ^ 2) := by
  let m := ⟪E,H⟫_ℂ
  have hEE : ⟪E,E⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hE
  have hL : ‖K - E‖ ^ 2 = hz - 1 := by rw [@norm_sub_sq ℂ, hK, hE, hone]; norm_num; ring
  have hOr : ⟪E,H - m • E⟫_ℂ = 0 := by rw [inner_sub_right, inner_smul_right, hEE, mul_one]; exact sub_self _
  have hR : ‖H - m • E‖ ^ 2 = ‖H‖ ^ 2 - ‖m‖ ^ 2 := by
    have ho : ⟪m • E,H - m • E⟫_ℂ = 0 := by simp [inner_smul_left, hOr]
    have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ ho
    rw [add_sub_cancel, norm_smul, hE, mul_one] at hn
    linarith
  have hI : ⟪K - E,H - m • E⟫_ℂ = ⟪K,H⟫_ℂ - m := by
    rw [inner_sub_left, hOr, sub_zero, inner_sub_right, inner_smul_right, hone, mul_one]
  have hs := norm_inner_le_norm (𝕜 := ℂ) (K - E) (H - m • E)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [mul_pow, hL, hR, hI, norm_sub_rev] at hh
  exact hh
#print axioms projection

theorem unnormalized (U Vv P : V) (hP : ‖P‖ = 1) (hv : ⟪P,U⟫_ℂ = 1) :
    let z := ‖U‖ ^ 2
    let m := ⟪U,Vv⟫_ℂ / (z : ℂ)
    ‖m - ⟪P,Vv⟫_ℂ‖ ^ 2 ≤ (z - 1) * (‖Vv‖ ^ 2 / z - ‖m‖ ^ 2) := by
  have hU : U ≠ 0 := by rintro rfl; simp at hv
  have hn := norm_pos_iff.mpr hU
  let t : ℂ := (‖U‖ : ℂ)
  have ht : t ≠ 0 := by simpa [t] using hn.ne'
  have hnt : ‖t‖ = ‖U‖ := by simp [t]
  have hct : starRingEnd ℂ t = t := by simp [t]
  have hK : ‖t • P‖ ^ 2 = ‖U‖ ^ 2 := by simp only [norm_smul, hP, hnt, mul_one]
  have hE : ‖t⁻¹ • U‖ = 1 := by simp [norm_smul, hnt, hn.ne']
  have hku : ⟪t • P,t⁻¹ • U⟫_ℂ = 1 := by simp [inner_smul_left, inner_smul_right, hv, hct, ht]
  have hkv : ⟪t • P,t⁻¹ • Vv⟫_ℂ = ⟪P,Vv⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, hct, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have huv : ⟪t⁻¹ • U,t⁻¹ • Vv⟫_ℂ = ⟪U,Vv⟫_ℂ / ((‖U‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, map_inv₀, hct, Complex.ofReal_pow]
    dsimp [t]; ring
  have hh : ‖t⁻¹ • Vv‖ ^ 2 = ‖Vv‖ ^ 2 / ‖U‖ ^ 2 := by
    rw [norm_smul, norm_inv, hnt]; ring
  simpa only [hkv, huv, hh] using projection (t⁻¹ • U) (t⁻¹ • Vv) (t • P) _ hK hE hku

variable {ι : Type*}
def col (s : ι → ℝ) (x : ι → V) (h : Summable (fun i => s i ^ 2 * ‖x i‖ ^ 2)) :
    lp (fun _ : ι => V) 2 :=
  ⟨fun i => (s i : ℂ) • x i, by
    apply memℓp_gen
    simpa [norm_smul, mul_pow, sq_abs] using h⟩

theorem col_sq (s : ι → ℝ) (x : ι → V) (h) :
    ‖col s x h‖ ^ 2 = ∑' i, s i ^ 2 * ‖x i‖ ^ 2 := by
  have hh := lp.norm_rpow_eq_tsum (E := fun _ : ι => V) (p := 2) (by norm_num) (col s x h)
  simpa [col, norm_smul, mul_pow, sq_abs] using hh

theorem col_inner (s t : ι → ℝ) (x y : ι → V) (h h') :
    ⟪col s x h,col t y h'⟫_ℂ = ∑' i, ((s i * t i : ℝ) : ℂ) * ⟪x i,y i⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪(s i : ℂ) • x i, (t i : ℂ) • y i⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]

#print axioms unnormalized

set_option maxHeartbeats 500000
set_option Elab.async false
/-- q=M-2w may be odd. No finiteness assumption on the spectral index ι. -/
theorem spectral (b : HilbertBasis ι ℂ V) (o : ι) (X : V →L[ℂ] V)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (ho : r o = 1) (q w : ℕ)
    (hz : Summable (fun i => r i ^ (q+2*w)))
    (hg : Summable (fun i => r i ^ q * ‖X (b i)‖ ^ 2)) :
    let z := ∑' i, r i ^ (q+2*w)
    let m := (∑' i, ((r i ^ (q+w) : ℝ) : ℂ) * ⟪b i,X (b i)⟫_ℂ) / (z : ℂ)
    let G := (∑' i, r i ^ q * ‖X (b i)‖ ^ 2) / z
    ‖m - ⟪b o,X (b o)⟫_ℂ‖ ^ 2 ≤ (z-1) * (G - ‖m‖ ^ 2) := by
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
  let P : lp (fun _ : ι => V) 2 := lp.single 2 o (b o)
  have hP : ‖P‖ = 1 := by
    unfold P
    rw [lp.norm_single (by norm_num : (0:ENNReal) < 2), hbs]
  have hv : ⟪P,U⟫_ℂ = 1 := by
    unfold P
    rw [lp.inner_single_left]
    change ⟪b o,(s o : ℂ) • b o⟫_ℂ = 1
    rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one (hbs o)]
    simp [s,t,ho]
  have hc : ⟪P,H⟫_ℂ = ⟪b o,X (b o)⟫_ℂ := by
    unfold P
    rw [lp.inner_single_left]
    change ⟪b o,(t o : ℂ) • X (b o)⟫_ℂ = _
    rw [inner_smul_right]; simp [t,ho]
  have hU2 : ‖U‖ ^ 2 = ∑' i, r i ^ (q+2*w) := by
    simpa only [U, hs,hbs,one_pow,mul_one] using col_sq s b hss
  have hH2 : ‖H‖ ^ 2 = ∑' i, r i ^ q * ‖X (b i)‖ ^ 2 := by
    simpa only [H,ht] using col_sq t (fun i => X (b i)) htt
  have hUH : ⟪U,H⟫_ℂ = ∑' i, ((r i ^ (q+w) : ℝ) : ℂ) * ⟪b i,X (b i)⟫_ℂ := by
    simpa only [U,H,hst] using col_inner s t b (fun i => X (b i)) hss htt
  simpa only [hU2, hH2, hUH, hc] using unnormalized U H P hP hv
#print axioms spectral
end YMThermalHS
