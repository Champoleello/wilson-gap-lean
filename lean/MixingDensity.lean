import CenterMass
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Two normalized nonnegative square roots on the same compact probability space.
Their overlap and the total variation of the densities have dimension-free bounds. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def tv (f g : X → ℝ) : ℝ := (∫ x, |(f x)^2 - (g x)^2| ∂μ) / 2

def affinity (f g : X → ℝ) : ℝ := ∫ x, f x * g x ∂μ

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem tv_nonneg (f g : X → ℝ) : 0 ≤ tv μ f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) zero_le_two

structure Density (f : X → ℝ) : Prop where
  cont : Continuous f
  nn : ∀ x, 0 ≤ f x
  unit : (∫ x, (f x)^2 ∂μ) = 1

variable {f g : X → ℝ}

theorem hellinger (hf : Density μ f) (hg : Density μ g) :
    1 - affinity μ f g ≤ tv μ f g ∧
    (tv μ f g)^2 ≤ 1 - (affinity μ f g)^2 := by
  let a (x : X) := f x - g x
  let b (x : X) := f x + g x
  have ha : Continuous a := hf.cont.sub hg.cont
  have hb : Continuous b := hf.cont.add hg.cont
  have hi : Integrable (fun x => (f x)^2) μ := finite_integral μ (hf.cont.pow 2)
  have hj : Integrable (fun x => (g x)^2) μ := finite_integral μ (hg.cont.pow 2)
  have hij : Integrable (fun x => (f x)^2+(g x)^2) μ := hi.add hj
  have hk : Integrable (fun x => 2*(f x * g x)) μ :=
    finite_integral μ (continuous_const (y := (2:ℝ)) |>.mul (hf.cont.mul hg.cont))
  have he : (∫ x, (a x)^2 ∂μ) = 2 - 2*affinity μ f g := by
    have h (x : X) : (a x)^2 = (f x)^2 + (g x)^2 - 2*(f x * g x) := by unfold a; ring
    simp_rw [h]
    rw [integral_sub hij hk, integral_add hi hj, integral_const_mul, hf.unit, hg.unit]
    unfold affinity; ring
  have hu : (∫ x, (b x)^2 ∂μ) = 2 + 2*affinity μ f g := by
    have h (x : X) : (b x)^2 = (f x)^2 + (g x)^2 + 2*(f x * g x) := by unfold b; ring
    simp_rw [h]
    rw [integral_add hij hk, integral_add hi hj, integral_const_mul, hf.unit, hg.unit]
    unfold affinity; ring
  constructor
  · have hl : (∫ x, (a x)^2 ∂μ) ≤ ∫ x, |(f x)^2 - (g x)^2| ∂μ := by
      apply integral_mono (finite_integral μ (ha.pow _))
        (finite_integral μ (((hf.cont.pow _).sub (hg.cont.pow _)).abs))
      intro x
      dsimp [a]
      rcases le_total (g x) (f x) with h|h
      · linarith only [le_abs_self ((f x)^2 - (g x)^2), mul_le_mul_of_nonneg_left h (hg.nn x)]
      · linarith only [neg_le_abs ((f x)^2 - (g x)^2), mul_le_mul_of_nonneg_left h (hf.nn x)]
    unfold tv
    linarith only [hl,he]
  · have hc := cs μ ha.abs hb.abs
    simp_rw [← abs_mul, sq_abs] at hc
    have hh (x : X) : a x * b x = (f x)^2 - (g x)^2 := by unfold a b; ring
    simp_rw [hh,he,hu] at hc
    unfold tv
    linarith only [hc]

#print axioms tv_nonneg
#print axioms hellinger
end YangMills.PurityGap.Mixing
