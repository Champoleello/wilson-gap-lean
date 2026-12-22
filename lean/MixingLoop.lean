import MixingBounds

/-! Exact normalization of the half-period kernel. Its squared density
lives on a single short periodic chain. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def scale (B : Kernel X) (r : ℝ) (x y : X) := r * B x y
def normalized (B : Kernel X) := scale B (Real.sqrt (squareMass μ B))⁻¹
def half (A : Kernel X) (n : ℕ) := normalized μ (power μ A n)

variable {A B : Kernel X}

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [T2Space X] [IsProbabilityMeasure μ] in
theorem scale_mass (B : Kernel X) (r : ℝ) :
    squareMass μ (scale B r) = r^2 * squareMass μ B := by
  unfold squareMass scale
  simp_rw [mul_pow,integral_const_mul]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [T2Space X] [IsProbabilityMeasure μ] in
theorem scale_convolve (B : Kernel X) (r : ℝ) :
    convolve μ (scale B r) (scale B r) = scale (convolve μ B B) (r^2) := by
  funext x y
  unfold scale convolve
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [T2Space X] [IsProbabilityMeasure μ] in
theorem wave (hb : Regular B) (hn : ∀ x y, 0 ≤ B x y) (hs : ∀ x y, B x y = B y x)
    (hp : 0 < squareMass μ B) : Wave μ (normalized μ B) := by
  unfold normalized
  refine ⟨continuous_const.mul hb,fun x y => mul_nonneg (by positivity) (hn x y),
    fun x y => congrArg (_ * ·) (hs x y), ?_⟩
  rw [scale_mass,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [T2Space X] [IsProbabilityMeasure μ] in
theorem power_nn (hn : ∀ x y, 0 ≤ A x y) (n : ℕ) :
    ∀ x y, 0 ≤ power μ A n x y := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    exact fun x y => integral_nonneg fun z => mul_nonneg (hn x z) (ih z y)

theorem half_wave (ha : Regular A) (hn : ∀ x y, 0 ≤ A x y) (hs : ∀ x y, A x y = A y x)
    (n : ℕ) (hp : 0 < loop μ A (2*(n+1))) : Wave μ (half μ A n) :=
  wave μ (power_regular μ ha n) (power_nn μ hn n) (power_symm μ ha hs n)
    (by rwa [loop_even μ ha hs n] at hp)

theorem ratio (ha : Regular A) (hs : ∀ x y, A x y = A y x) (n : ℕ) :
    purity μ (half μ A n) = loop μ A (2*(2*(n+1))) / loop μ A (2*(n+1)) ^ 2 := by
  have hn : 0 ≤ squareMass μ (power μ A n) :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [loop_even μ ha hs n,show 2*(2*(n+1))=2*((n+n+1)+1) by omega,
    loop_even μ ha hs,power_add μ ha]
  unfold purity half normalized
  rw [scale_convolve,scale_mass,inv_pow,Real.sq_sqrt hn,inv_pow,div_eq_mul_inv,mul_comm]

#print axioms scale_mass
#print axioms scale_convolve
#print axioms wave
#print axioms power_nn
#print axioms half_wave
#print axioms ratio
end YangMills.PurityGap.Mixing
