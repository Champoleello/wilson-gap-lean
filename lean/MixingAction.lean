import MixingDensity

/-! A compact nonnegative symmetric kernel B of unit squared mass.
The two probability densities are B² and the product of its marginals. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

structure Wave (B : Kernel X) : Prop where
  cont : Regular B
  nn : ∀ x y, 0 ≤ B x y
  symm : ∀ x y, B x y = B y x
  unit : squareMass μ B = 1

def product (u : X → ℝ) (p : X × X) := u p.1 * u p.2
def act (B : Kernel X) (v : X → ℝ) (x : X) := ∫ y, B x y * v y ∂μ
def marginal (B : Kernel X) (x : X) := Real.sqrt (∫ y, B x y ^ 2 ∂μ)
def mixing (B : Kernel X) := tv (μ.prod μ) (Function.uncurry B) (product (marginal μ B))

variable {B : Kernel X} {v u : X → ℝ}

omit [T2Space X] in
theorem joint (h : Wave μ B) : Density (μ.prod μ) (Function.uncurry B) :=
  ⟨h.cont,fun p => h.nn p.1 p.2,(mass_prod μ h.cont).trans h.unit⟩

omit [T2Space X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem independent (h : Density μ v) : Density (μ.prod μ) (product v) := by
  refine ⟨(h.cont.comp continuous_fst).mul (h.cont.comp continuous_snd),
    fun _ => mul_nonneg (h.nn _) (h.nn _),?_⟩
  unfold product
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x => (v x)^2) (fun x => (v x)^2),h.unit,one_mul]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [T2Space X] [IsProbabilityMeasure μ] in
theorem marginal_sq (B : Kernel X) (x : X) :
    (marginal μ B x)^2 = ∫ y, B x y ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem marg (h : Wave μ B) : Density μ (marginal μ B) := by
  refine ⟨?_,fun _ => Real.sqrt_nonneg _,?_⟩
  · have hc : Continuous (Function.uncurry (fun x y => (B x y)^2)) := h.cont.pow 2
    have hs := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
    simp only [Measure.restrict_univ] at hs
    exact hs.sqrt
  · simp_rw [marginal_sq]
    exact h.unit

theorem act_cont (hb : Regular B) (hv : Continuous v) : Continuous (act μ B v) := by
  have hc : Continuous (Function.uncurry (fun x y => B x y * v y)) :=
    hb.mul (hv.comp continuous_snd)
  have hs := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  simp only [Measure.restrict_univ] at hs
  exact hs

omit [T2Space X] in
theorem affinity_eq (hb : Regular B) (hv : Continuous v) :
    affinity (μ.prod μ) (Function.uncurry B) (product v) =
      ∫ x, v x * act μ B v x ∂μ := by
  have hi : Continuous (fun p : X × X => B p.1 p.2 * (v p.1 * v p.2)) :=
    hb.mul ((hv.comp continuous_fst).mul (hv.comp continuous_snd))
  unfold affinity product Function.uncurry
  rw [integral_prod _ (finite_integral (μ.prod μ) hi)]
  apply integral_congr_ae
  filter_upwards with x
  unfold act
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

omit [T2Space X] in
theorem adjoint (h : Wave μ B) (hu : Continuous u) (hv : Continuous v) :
    (∫ x, u x * act μ B v x ∂μ) = ∫ y, v y * act μ B u y ∂μ := by
  have hi : Continuous (Function.uncurry (fun x y => u x * (B x y * v y))) :=
    (hu.comp continuous_fst).mul (h.cont.mul (hv.comp continuous_snd))
  unfold act
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (finite_integral (μ.prod μ) hi)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [h.symm y x]
  ring

omit [T2Space X] in
theorem act_twice (hb : Regular B) (hv : Continuous v) :
    act μ B (act μ B v) = act μ (convolve μ B B) v := by
  funext x
  have hi : Continuous (Function.uncurry (fun z y => B x z * (B z y * v y))) :=
    (pair hb continuous_const continuous_fst).mul (hb.mul (hv.comp continuous_snd))
  unfold act convolve
  simp_rw [← integral_const_mul,← integral_mul_const,mul_assoc]
  exact integral_integral_swap (finite_integral (μ.prod μ) hi)

theorem energy (h : Wave μ B) (hv : Continuous v) :
    (∫ x, (act μ B v x)^2 ∂μ) =
      affinity (μ.prod μ) (Function.uncurry (convolve μ B B)) (product v) := by
  simp_rw [pow_two]
  rw [adjoint μ h (act_cont μ h.cont hv) hv,act_twice μ h.cont hv,
    affinity_eq μ (convolve_regular μ h.cont h.cont) hv]

#print axioms joint
#print axioms independent
#print axioms marg
#print axioms act_cont
#print axioms affinity_eq
#print axioms adjoint
#print axioms act_twice
#print axioms energy
end YangMills.PurityGap.Mixing
