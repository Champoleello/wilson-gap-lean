import GibbsGrid
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Derivation of the supporting-line estimate directly from the Gibbs integrals.
Only positivity, integrability, and exp x ≥ 1 + x are needed. -/
noncomputable section
namespace YangMills.PurityGap.Gibbs
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : X → ℝ)

def Z (b : ℝ) : ℝ := ∫ x, Real.exp (-b*A x) ∂μ
def energy (b : ℝ) : ℝ := (∫ x, A x * Real.exp (-b*A x) ∂μ) / Z μ A b

theorem pointwise (a b x u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1+Real.log u - Real.log v) * Real.exp (-a*x) + (a-b)*(x*Real.exp (-a*x)) ≤
      (u/v) * Real.exp (-b*x) := by
  let t := Real.log u - Real.log v + (a-b)*x
  have he : Real.exp t * Real.exp (-a*x) = (u/v) * Real.exp (-b*x) := by
    rw [← Real.exp_add,show t + -a*x = Real.log u - Real.log v + -b*x by dsimp [t]; ring,
      Real.exp_add,Real.exp_sub,Real.exp_log hu,Real.exp_log hv]
  rw [← he]
  exact le_trans (le_of_eq (show _ = (t+1) * Real.exp (-a*x) by dsimp [t]; ring))
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le)

theorem expected_tangent {a b : ℝ} (ha : 0 < Z μ A a) (hb : 0 < Z μ A b)
    (ia : Integrable (fun x => Real.exp (-a*A x)) μ)
    (ib : Integrable (fun x => Real.exp (-b*A x)) μ)
    (im : Integrable (fun x => A x * Real.exp (-a*A x)) μ) :
    (a-b)*energy μ A a ≤ Real.log (Z μ A b) - Real.log (Z μ A a) := by
  have h := integral_mono
    ((ia.const_mul (1+Real.log (Z μ A a) - Real.log (Z μ A b))).add
      (im.const_mul (a-b))) (ib.const_mul (Z μ A a / Z μ A b))
    (fun x => pointwise a b (A x) _ _ ha hb)
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.const_mul _) (im.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  change (1+Real.log (Z μ A a) - Real.log (Z μ A b)) * Z μ A a +
    (a-b) * (∫ x, A x * Real.exp (-a*A x) ∂μ) ≤ (Z μ A a / Z μ A b) * Z μ A b at h
  rw [div_mul_cancel₀ _ hb.ne'] at h
  unfold energy
  rw [← mul_div_assoc,div_le_iff₀ ha]
  linarith only [h]

theorem canonical [IsProbabilityMeasure μ] [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] (c : Continuous A) :
    Law (fun b => Real.log (Z μ A b)) (energy μ A) := by
  have ce (b : ℝ) : Continuous (fun x => Real.exp (-b*A x)) :=
    Real.continuous_exp.comp (c.const_mul _)
  have ie (b : ℝ) : Integrable (fun x => Real.exp (-b*A x)) μ :=
    (ce b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos (b : ℝ) : 0 < Z μ A b := integral_exp_pos (ie b)
  refine ⟨?_,fun a b => expected_tangent μ A (pos a) (pos b) (ie a) (ie b) ?_⟩
  · simp [Z]
  · exact (c.mul (ce a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Law.antitone {F U : ℝ → ℝ} (H : Law F U) : Antitone U := by
  intro a b hab
  rcases hab.eq_or_lt with he|hl
  · rw [he]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    linarith only [H.tangent a b,H.tangent b a]

theorem energy_range [IsProbabilityMeasure μ] [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] (c : Continuous A) {M : ℝ} (h : ∀ x, 0 ≤ A x ∧ A x ≤ M)
    (b : ℝ) : 0 ≤ energy μ A b ∧ energy μ A b ≤ M := by
  have ce : Continuous (fun x => Real.exp (-b*A x)) := Real.continuous_exp.comp (c.const_mul _)
  have ie : Integrable (fun x => Real.exp (-b*A x)) μ :=
    ce.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have im : Integrable (fun x => A x * Real.exp (-b*A x)) μ :=
    (c.mul ce).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pos : 0 < Z μ A b := integral_exp_pos ie
  unfold energy
  refine ⟨div_nonneg (integral_nonneg (fun x => mul_nonneg (h x).1
    (Real.exp_pos _).le)) pos.le,(div_le_iff₀ pos).mpr ?_⟩
  unfold Z
  rw [← integral_const_mul]
  exact integral_mono im (ie.const_mul _) fun x =>
    mul_le_mul_of_nonneg_right (h x).2 (Real.exp_pos _).le

#print axioms energy_range
#print axioms expected_tangent
#print axioms canonical
#print axioms Law.antitone
end YangMills.PurityGap.Gibbs
