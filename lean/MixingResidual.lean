import MixingBounds

/-! Quadratic residual on one boundary. Its squared L² norm is one minus
the mass captured by the reference square root of the slice marginal. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {B : Kernel X}

def captured (B : Kernel X) := ∫ x, (act μ B (marginal μ B) x)^2 ∂μ
def residual (B : Kernel X) (x y : X) :=
  B x y - marginal μ B x * act μ B (marginal μ B) y

theorem residual_cont (h : Wave μ B) : Regular (residual μ B) := by
  have hc := (marg μ h).cont
  exact h.cont.sub ((hc.comp continuous_fst).mul ((act_cont μ h.cont hc).comp continuous_snd))

theorem captured_bounds (h : Wave μ B) :
    (captured μ B)^2 ≤ purity μ B ∧ purity μ B ≤ captured μ B := by
  refine ⟨?_,energy_ge μ h⟩
  have hu := marg μ h
  have hc := convolve_regular μ h.cont h.cont
  have he := cs (μ.prod μ) hc (independent μ hu).cont
  rw [(independent μ hu).unit,mul_one] at he
  unfold captured
  rw [energy μ h hu.cont]
  exact he.trans_eq (mass_prod μ hc)

omit [T2Space X] [SecondCountableTopology X] in
theorem slice_decomposition {f u : X → ℝ} (hf : Continuous f) (hu : Density μ u) :
    let a := ∫ x, f x * u x ∂μ
    (∫ x, (f x - u x * a)^2 ∂μ) = (∫ x, (f x)^2 ∂μ) - a^2 := by
  intro a
  have hi : Integrable (fun x => (f x)^2) μ := finite_integral μ (hf.pow 2)
  have hj : Integrable (fun x => (u x)^2 * a^2) μ :=
    finite_integral μ ((hu.cont.pow 2).mul continuous_const)
  have hk : Integrable (fun x => f x * u x * (2*a)) μ :=
    finite_integral μ ((hf.mul hu.cont).mul continuous_const)
  have he (x : X) : (f x - u x * a)^2 =
      (f x)^2 - f x * u x * (2*a) + (u x)^2 * a^2 := by ring
  simp_rw [he]
  have hs : Integrable (fun x => (f x)^2 - f x * u x * (2*a)) μ := hi.sub hk
  rw [integral_add hs hj, integral_sub hi hk, integral_mul_const, integral_mul_const,hu.unit]
  unfold a
  ring

theorem variance (h : Wave μ B) :
    squareMass μ (residual μ B) = 1 - captured μ B := by
  have hr := residual_cont μ h
  have hm := marg μ h
  have hc := act_cont μ h.cont hm.cont
  have hir : Integrable (fun p : X × X => (residual μ B p.1 p.2)^2) (μ.prod μ) :=
    finite_integral (μ.prod μ) (hr.pow 2)
  rw [← mass_prod μ hr,integral_prod_symm _ hir]
  have hi : Integrable (fun x => marginal μ B x ^ 2) μ := finite_integral μ (hm.cont.pow 2)
  have hj : Integrable (fun x => (act μ B (marginal μ B) x)^2) μ := finite_integral μ (hc.pow 2)
  unfold captured
  rw [← hm.unit,← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with y
  unfold residual act
  simp_rw [fun x => h.symm x y, marginal_sq]
  exact slice_decomposition μ (f := B y) (pair h.cont continuous_const continuous_id) hm

theorem sandwich (h : Wave μ B) :
    0 ≤ squareMass μ (residual μ B) ∧
    (1-squareMass μ (residual μ B))^2 ≤ purity μ B ∧
    purity μ B ≤ 1-squareMass μ (residual μ B) := by
  refine ⟨integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _)),?_⟩
  rw [variance μ h,sub_sub_cancel]
  exact captured_bounds μ h

#print axioms residual_cont
#print axioms captured_bounds
#print axioms slice_decomposition
#print axioms variance
#print axioms sandwich
end YangMills.PurityGap.Mixing
