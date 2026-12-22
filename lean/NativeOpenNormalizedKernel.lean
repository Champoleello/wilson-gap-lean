import NativeOpenStencil

/-! Scale the exact open Wilson kernel by the same scalar per step. -/
set_option autoImplicit false
noncomputable section
namespace YM.Slice.OpenConcat
open Function MeasureTheory Measure Lattice TimeKernel Wilson
open scoped BigOperators
variable {G : Gauge} {a : Axis} {n : Side}

def scaledPulse (B : Brick a G n) (β lam : ℝ) (x y : Leaf G a n) : ℂ :=
  ((lam⁻¹ : ℝ) : ℂ)^B.width * B.pulse β x y

theorem scaled_concat (B H : Brick a G n) (β lam : ℝ) (x y : Leaf G a n) :
    scaledPulse (concat B H) β lam x y =
      ∫ z, scaledPulse B β lam x z * scaledPulse H β lam z y ∂trans n G a := by
  unfold scaledPulse
  rw [concat_width,concat_pulse,pow_add, ← integral_const_mul]
  congr 1
  funext z
  ring

@[simp] theorem scaled_reflect (B : Brick a G n) (β lam : ℝ) :
    scaledPulse B.reflect β lam = op (scaledPulse B β lam) := by
  funext x y
  simp [scaledPulse,Brick.reflect_pulse,op]

@[simp] theorem scaled_free (β lam : ℝ) (x y : Leaf G a n) :
    scaledPulse (Brick.step a G n) β lam x y = ((lam⁻¹ : ℝ) : ℂ) * heat a β x y := by
  simp [scaledPulse]

def scaledRight (β lam : ℝ) (P : K (Leaf G a n)) : ℕ → K (Leaf G a n)
  | 0 => P
  | k+1 => fun x y => ∫ z, (scaledRight β lam P k) x z *
      (((lam⁻¹ : ℝ) : ℂ) * heat a β z y) ∂trans n G a

@[simp] theorem scaled_appendSteps (B : Brick a G n) (β lam : ℝ) (k : ℕ) :
    scaledPulse (appendSteps B k) β lam = scaledRight β lam (scaledPulse B β lam) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x y
    simp [appendSteps,scaled_concat,ih,scaledRight]

theorem scaled_combine {ι : Type*} [Fintype ι] (w : ℕ) (B : ι → Brick a G n)
    (h : ∀ i, (B i).joints=w) (c : ι → ℂ) (β lam : ℝ) (x y : Leaf G a n) :
    scaledPulse (combine w B h c) β lam x y = ∑ i, c i * scaledPulse (B i) β lam x y := by
  unfold scaledPulse
  rw [combine_pulse,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change _ ^ (w+1) * (c i * _) = c i * (_ ^ ((B i).joints+1) * _)
  rw [h i]
  ring

theorem normalized_stencil_kernel (B : Brick a G n) (k : Fin 3 → ℕ) (cap : ℕ) (h : ∀ j, k j ≤ cap)
    (c : Fin 3 → ℂ) (β lam : ℝ) (x y : Leaf G a n) :
    scaledPulse (stencil B k cap h c) β lam x y = ∑ j, c j *
      scaledRight β lam
        (fun u v => ∫ z, scaledRight β lam (op (scaledPulse B β lam)) (k j) u z *
          scaledPulse B β lam z v ∂trans n G a)
        (cap-k j) x y := by
  simp only [stencil, scaled_combine, placement, scaled_appendSteps]
  congr 1
  funext j
  congr 1
  have he : scaledPulse (concat (appendSteps B.reflect (k j)) B) β lam =
      fun u v => ∫ z, scaledRight β lam (op (scaledPulse B β lam)) (k j) u z *
        scaledPulse B β lam z v ∂trans n G a := by
    funext u v
    rw [scaled_concat,scaled_appendSteps,scaled_reflect]
  rw [he]

/-- The factor on the width-w native pulse agrees with the Packet-4 scalar. -/
theorem normalizing_factor (lam : ℝ) (w : ℕ) :
    (((lam⁻¹ : ℝ) : ℂ)^w) = (((lam^w)⁻¹ : ℝ) : ℂ) := by
  norm_cast
  exact inv_pow lam w

#print axioms normalized_stencil_kernel
#print axioms normalizing_factor
end YM.Slice.OpenConcat
