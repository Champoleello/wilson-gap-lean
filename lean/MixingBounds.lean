import MixingAction

/-! No spectral limit enters the comparison. A test against any product
density is sufficient. The converse uses the actual marginal. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {B : Kernel X} {u : X → ℝ}

def purity (B : Kernel X) := squareMass μ (convolve μ B B)

theorem product_lower (h : Wave μ B) (hu : Density μ u) :
    (affinity (μ.prod μ) (Function.uncurry B) (product u))^4 ≤ purity μ B := by
  have h₁ := cs μ hu.cont (act_cont μ h.cont hu.cont)
  rw [hu.unit, one_mul, ← affinity_eq μ h.cont hu.cont, energy μ h hu.cont] at h₁
  have h₂ := cs (μ.prod μ) (convolve_regular μ h.cont h.cont) (independent μ hu).cont
  rw [(independent μ hu).unit, mul_one] at h₂
  rw [show 4=2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  exact h₂.trans_eq (mass_prod μ (convolve_regular μ h.cont h.cont))

omit [T2Space X] [SecondCountableTopology X] in
theorem overlap_le (h : Wave μ B) (x y : X) :
    convolve μ B B x y ≤ marginal μ B x * marginal μ B y := by
  have he : convolve μ B B x y = ∫ z, B x z * B y z ∂μ := by
    unfold convolve
    simp_rw [fun z => h.symm z y]
  have hc := cs μ (u := B x) (v := B y)
    (pair h.cont continuous_const continuous_id) (pair h.cont continuous_const continuous_id)
  rw [he]
  have hd : 0 ≤ marginal μ B x * marginal μ B y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hd
  rw [mul_pow,marginal_sq,marginal_sq]
  exact hc

theorem act_le (h : Wave μ B) (x : X) :
    0 ≤ act μ B (marginal μ B) x ∧ act μ B (marginal μ B) x ≤ marginal μ B x := by
  have hv := marg μ h
  refine ⟨integral_nonneg (fun _ => mul_nonneg (h.nn _ _) (hv.nn _)),?_⟩
  have hc := cs μ (u := B x) (pair h.cont continuous_const continuous_id) hv.cont
  apply le_of_sq_le_sq _ (hv.nn _)
  rw [marginal_sq]
  rw [hv.unit,mul_one] at hc
  exact hc

theorem energy_ge (h : Wave μ B) :
    purity μ B ≤ ∫ x, (act μ B (marginal μ B) x)^2 ∂μ := by
  let v := marginal μ B
  let C := convolve μ B B
  have hv : Density μ v := marg μ h
  have hc : Regular C := convolve_regular μ h.cont h.cont
  have hp := independent μ hv
  calc
    _ = ∫ p : X × X, (C p.1 p.2)^2 ∂(μ.prod μ) := (mass_prod μ hc).symm
    _ ≤ affinity (μ.prod μ) (Function.uncurry C) (product v) := by
      apply integral_mono (finite_integral (μ.prod μ) (hc.pow 2))
        (finite_integral (μ.prod μ) (hc.mul hp.cont))
      intro p
      change (C p.1 p.2)^2 ≤ C p.1 p.2 * (v p.1 * v p.2)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (overlap_le μ h _ _)
        (integral_nonneg fun _ => mul_nonneg (h.nn _ _) (h.nn _ _))
    _ = ∫ x, (act μ B v x)^2 ∂μ := (energy μ h hv.cont).symm

theorem product_upper (h : Wave μ B) :
    purity μ B ≤ affinity (μ.prod μ) (Function.uncurry B) (product (marginal μ B)) := by
  let v := marginal μ B
  have hv : Density μ v := marg μ h
  calc
    _ ≤ ∫ x, (act μ B v x)^2 ∂μ := energy_ge μ h
    _ ≤ ∫ x, v x * act μ B v x ∂μ := by
      have hh := act_cont μ h.cont hv.cont
      apply integral_mono (finite_integral μ (hh.pow 2)) (finite_integral μ (hv.cont.mul hh))
      intro x
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (act_le μ h x).2 (act_le μ h x).1
    _ = _ := (affinity_eq μ h.cont hv.cont).symm

theorem sufficient (h : Wave μ B) (hu : Density μ u) {ε : ℝ} (he : ε ≤ 1)
    (ht : tv (μ.prod μ) (Function.uncurry B) (product u) ≤ ε) :
    (1-ε)^4 ≤ purity μ B := by
  have hh := (hellinger _ (joint μ h) (independent μ hu)).1
  exact (pow_le_pow_left₀ (sub_nonneg.mpr he) (by linarith only [hh,ht]) 4).trans
    (product_lower μ h hu)

theorem necessary (h : Wave μ B) :
    (mixing μ B)^2 + (purity μ B)^2 ≤ 1 := by
  have ha := (hellinger _ (joint μ h) (independent μ (marg μ h))).2
  have hp : 0 ≤ purity μ B := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  unfold mixing
  linarith only [ha,pow_le_pow_left₀ hp (product_upper μ h) 2]

#print axioms product_lower
#print axioms overlap_le
#print axioms act_le
#print axioms energy_ge
#print axioms product_upper
#print axioms sufficient
#print axioms necessary
end YangMills.PurityGap.Mixing
