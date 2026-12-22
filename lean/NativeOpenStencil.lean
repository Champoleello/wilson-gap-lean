import NativeOpenConcat

/-! The fixed mark made of three placements with a common padded width. -/
set_option autoImplicit false
noncomputable section
namespace YM.Slice.OpenConcat
open Function MeasureTheory Lattice TimeKernel Wilson
open scoped BigOperators
variable {G : Gauge} {a : Axis} {n : Side}

def appendSteps (B : Brick a G n) : ℕ → Brick a G n
  | 0 => B
  | k+1 => concat (appendSteps B k) (Brick.step a G n)

@[simp] theorem appendSteps_width (B : Brick a G n) (k : ℕ) :
    (appendSteps B k).width = B.width+k := by
  induction k <;> simp [appendSteps, *, Nat.add_assoc]

@[simp] theorem appendSteps_value (B : Brick a G n) (k : ℕ) (t : Per n) (U : Config G n) :
    (appendSteps B k).value t U = B.value t U := by
  induction k <;> simp [appendSteps, *]

/-- Right convolution by exactly k free one-step kernels, including k=0. -/
def freeRight (β : ℝ) (P : K (Leaf G a n)) : ℕ → K (Leaf G a n)
  | 0 => P
  | k+1 => fun x y => ∫ z, (freeRight β P k) x z * heat a β z y ∂trans n G a

@[simp] theorem appendSteps_pulse (β : ℝ) (B : Brick a G n) (k : ℕ) :
    (appendSteps B k).pulse β = freeRight β (B.pulse β) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x y
    simp [appendSteps,concat_pulse,ih,freeRight]

private def reSymbol (w : ℕ) (B : Brick a G n) (h : B.joints = w) : FieldTest w G a n :=
  h ▸ B.symbol

private lemma reCont (w : ℕ) (B : Brick a G n) (h : B.joints = w) :
    Continuous (reSymbol w B h) := by
  subst w
  exact B.reads

private lemma rePulse (β : ℝ) (w : ℕ) (B : Brick a G n) (h : B.joints = w) (x y : Leaf G a n) :
    testB β (reSymbol w B h) x y = B.pulse β x y := by
  subst w
  rfl

private lemma reCrop (w : ℕ) (B : Brick a G n) (h : B.joints = w) (t : Per n) (U : Config G n) :
    reSymbol w B h (crop a t w (leaves a U)) = B.value t U := by
  subst w
  rfl

/-- Linear combination of fixed arity marks whose window widths have been synchronized. -/
def combine {ι : Type*} [Fintype ι] (w : ℕ) (B : ι → Brick a G n) (h : ∀ i, (B i).joints=w)
    (c : ι → ℂ) : Brick a G n :=
  ⟨w, fun s => ∑ i, c i * reSymbol w (B i) (h i) s,
    continuous_finsetSum _ fun i _ => continuous_const.mul (reCont w (B i) (h i))⟩

@[simp] theorem combine_value {ι : Type*} [Fintype ι] (w : ℕ) (B : ι → Brick a G n)
    (h : ∀ i, (B i).joints=w) (c : ι → ℂ) (t : Per n) (U : Config G n) :
    (combine w B h c).value t U = ∑ i, c i * (B i).value t U := by
  change (∑ i, c i * reSymbol w (B i) (h i) (crop a t w (leaves a U))) = _
  simp only [reCrop]

@[simp] theorem combine_pulse {ι : Type*} [Fintype ι] (w : ℕ) (B : ι → Brick a G n)
    (h : ∀ i, (B i).joints=w) (c : ι → ℂ) (β : ℝ) (x y : Leaf G a n) :
    (combine w B h c).pulse β x y = ∑ i, c i * (B i).pulse β x y := by
  classical
  unfold Brick.pulse
  change (∫ v, (∑ i, c i * reSymbol w (B i) (h i) (seed x y v)) * weightFrame β (seed x y v)
    ∂middle n a G w) = _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · congr 1
    funext i
    rw [integral_const_mul]
    exact congrArg (fun z : ℂ => c i * z) (rePulse β w (B i) (h i) x y)
  · intro i hi
    exact (integ_segment β (reSymbol w (B i) (h i)) (reCont w (B i) (h i)) x y).const_mul (c i)

/-- A reflected mark, k steps, the same mark, then cap−k steps. -/
def placement (B : Brick a G n) (k cap : ℕ) : Brick a G n :=
  appendSteps (concat (appendSteps B.reflect k) B) (cap-k)

theorem placement_width (B : Brick a G n) {k cap : ℕ} (h : k≤cap) :
    (placement B k cap).width = B.width+B.width+cap := by
  simp [placement]
  omega

@[simp] theorem placement_value (B : Brick a G n) (k cap : ℕ) (t : Per n) (U : Config G n) :
    (placement B k cap).value t U = B.reflect.value t U * B.value (t+B.width+k) U := by
  simp [placement, Nat.cast_add, add_assoc]

/-- The neutral finite stencil; taking k_j=(n+j)dD and cap=k_2 gives K_n's native mark. -/
def stencil (B : Brick a G n) (k : Fin 3 → ℕ) (cap : ℕ) (h : ∀ j, k j ≤ cap)
    (c : Fin 3 → ℂ) : Brick a G n :=
  combine (B.width+B.width+cap-1) (fun j => placement B (k j) cap)
    (fun j => by
      have hj := placement_width B (h j)
      have hp := B.width_pos
      change (placement B (k j) cap).joints + 1 = _ at hj
      omega) c

theorem stencil_value (B : Brick a G n) (k : Fin 3 → ℕ) (cap : ℕ) (h : ∀ j, k j ≤ cap)
    (c : Fin 3 → ℂ) (t : Per n) (U : Config G n) :
    (stencil B k cap h c).value t U = ∑ j, c j * (B.reflect.value t U * B.value (t+B.width+k j) U) := by
  simp [stencil]

theorem stencil_pulse (B : Brick a G n) (k : Fin 3 → ℕ) (cap : ℕ) (h : ∀ j, k j ≤ cap)
    (c : Fin 3 → ℂ) (β : ℝ) (x y : Leaf G a n) :
    (stencil B k cap h c).pulse β x y = ∑ j, c j *
      freeRight β
        (fun u v => ∫ z, freeRight β (op (B.pulse β)) (k j) u z * B.pulse β z v ∂trans n G a)
        (cap-k j) x y := by
  simp only [stencil,combine_pulse,placement,appendSteps_pulse]
  -- Do not use any trace theorem: every kernel remains at its two separate endpoints.
  congr 1
  funext j
  congr 1
  have he : (concat (appendSteps B.reflect (k j)) B).pulse β =
      fun u v => ∫ z, freeRight β (op (B.pulse β)) (k j) u z * B.pulse β z v ∂trans n G a := by
    funext u v
    rw [concat_pulse,appendSteps_pulse,Brick.reflect_pulse]
  rw [he]

#print axioms stencil_value
#print axioms stencil_pulse
end YM.Slice.OpenConcat
