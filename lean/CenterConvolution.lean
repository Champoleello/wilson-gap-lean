import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer kernels on a compact probability space. The power indexed by n
has n+1 edges. All products and changes of variables below are finite. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
abbrev Kernel (X : Type*) := X → X → ℝ
abbrev Regular (K : Kernel X) := Continuous (Function.uncurry K)
def convolve (A B : Kernel X) (x y : X) := ∫ z, A x z * B z y ∂μ
def power (K : Kernel X) : ℕ → Kernel X
  | 0 => K
  | n+1 => convolve μ K (power K n)

variable {A B C : Kernel X}

omit [SecondCountableTopology X] in
theorem finite_integral {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem pair {Y : Type*} [TopologicalSpace Y] {u v : Y → X}
    (h : Regular A) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => A (u t) (v t)) := h.comp (hu.prodMk hv)

variable [T2Space X]

theorem convolve_regular (ha : Regular A) (hb : Regular B) : Regular (convolve μ A B) := by
  let f (p : X × X) (z : X) := A p.1 z * B z p.2
  have hc : Continuous (Function.uncurry f) :=
    (pair ha (continuous_fst.fst) continuous_snd).mul
      (pair hb continuous_snd (continuous_fst.snd))
  have hs := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  simp only [Measure.restrict_univ] at hs
  exact hs

theorem power_regular (h : Regular A) (n : ℕ) : Regular (power μ A n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact convolve_regular μ h ih

omit [T2Space X] in
theorem assoc (ha : Regular A) (hb : Regular B) (hc : Regular C) :
    convolve μ A (convolve μ B C) = convolve μ (convolve μ A B) C := by
  funext x y
  let f (u v : X) := A x u * (B u v * C v y)
  have h : Continuous (Function.uncurry f) :=
    (pair ha continuous_const continuous_fst).mul
      (hb.mul (pair hc continuous_snd continuous_const))
  have hi := finite_integral (μ.prod μ) h
  unfold convolve
  simp_rw [← integral_const_mul,← integral_mul_const,mul_assoc]
  exact integral_integral_swap hi

theorem power_add (ha : Regular A) (m n : ℕ) :
    power μ A (m+n+1) = convolve μ (power μ A m) (power μ A n) := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [Nat.succ_add,power,ih]
    exact assoc μ ha (power_regular μ ha m) (power_regular μ ha n)

theorem power_symm (ha : Regular A) (hs : ∀ x y, A x y = A y x)
    (n : ℕ) (x y : X) : power μ A n x y = power μ A n y x := by
  induction n generalizing x y with
  | zero => exact hs x y
  | succ n ih =>
    have h := power_add μ ha n 0
    rw [Nat.add_zero] at h
    conv_lhs => rw [power]
    conv_rhs => rw [h,power]
    apply integral_congr_ae
    filter_upwards with z
    rw [hs x z,ih z y,mul_comm]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem invariant_integral {F : X → X} (hp : MeasurePreserving F μ μ)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f (F x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]

theorem power_invariant (ha : Regular A) {F : X → X}
    (hp : MeasurePreserving F μ μ)
    (h : ∀ x y, A (F x) (F y) = A x y)
    (n : ℕ) (x y : X) : power μ A n (F x) (F y) = power μ A n x y := by
  induction n generalizing x y with
  | zero => exact h x y
  | succ n ih =>
    let f (z : X) := A (F x) z * power μ A n z (F y)
    have hf : Continuous f := (pair ha continuous_const continuous_id).mul
      (pair (power_regular μ ha n) continuous_id continuous_const)
    change (∫ z, f z ∂μ) = ∫ z, A x z * power μ A n z y ∂μ
    rw [← invariant_integral μ hp hf]
    apply integral_congr_ae
    filter_upwards with z
    unfold f
    rw [h,ih]

#print axioms power_add
#print axioms power_symm
#print axioms power_invariant
end YangMills.PurityGap.Center
