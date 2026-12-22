import CenterOrbit
import CenterConvolution

/-! Compactness is used for one fixed box and one fixed number of steps.
There is no uniformity in either of those sizes. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : X → X → Prop} {A B : ℝ → Kernel X}

def minimum (u : Y → ℝ) : ℝ := sInf (u '' univ)

theorem minimum_spec [CompactSpace Y] [Nonempty Y] {u : Y → ℝ} (h : Continuous u) :
    (∃ x, u x = minimum u) ∧ ∀ x, minimum u ≤ u x := by
  obtain ⟨x,hx,he⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuousOn
  have hh : IsLeast (u '' univ) (u x) := by
    refine ⟨mem_image_of_mem u hx,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact he hz
  unfold minimum
  rw [hh.csInf_eq]
  exact ⟨⟨x,rfl⟩,fun z => he (mem_univ z)⟩

structure Barrier (R : X → X → Prop) (A : ℝ → Kernel X) where
  cost : Kernel X
  continuous : Regular cost
  nonneg : ∀ x y, 0 ≤ cost x y
  rigid : ∀ x y, cost x y = 0 → R x y
  positive : ∀ β : ℝ, 0 ≤ β → ∀ x y, 0 ≤ A β x y
  bound : ∀ β : ℝ, 0 ≤ β → ∀ x y, A β x y ≤ Real.exp (-β * cost x y)

/-- Minimize first, then bound a normalized integral by the maximum of
its integrand. A zero cost has a minimizing witness. -/
def integrated [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (e : X → X → Y → ℝ) (w : ℝ → X → X → Y → ℝ)
    (he : Continuous (fun p : (X × X) × Y => e p.1.1 p.1.2 p.2))
    (hn : ∀ x y z, 0 ≤ e x y z) (hz : ∀ x y z, e x y z = 0 → R x y)
    (hw : ∀ β x y, Continuous (w β x y))
    (ha : ∀ β : ℝ, 0 ≤ β → ∀ x y z, 0 ≤ w β x y z)
    (hb : ∀ β : ℝ, 0 ≤ β → ∀ x y z, w β x y z ≤ Real.exp (-β * e x y z)) :
    Barrier R (fun β x y => ∫ z, w β x y z ∂ν) := by
  have spec (x y : X) := minimum_spec (u := e x y)
    (show Continuous (e x y) from he.comp ((continuous_const (y := (x,y))).prodMk continuous_id))
  refine ⟨fun x y => minimum (e x y),?_,?_,?_,?_,?_⟩
  · exact isCompact_univ.continuous_sInf (f := fun p : X × X => e p.1 p.2) he
  · intro x y
    obtain ⟨z,hz'⟩ := (spec x y).1
    exact hz' ▸ hn x y z
  · intro x y h
    obtain ⟨z,hz'⟩ := (spec x y).1
    exact hz x y z (hz'.trans h)
  · intro β h x y
    exact integral_nonneg (ha β h x y)
  · intro β h x y
    have hh : ∀ z, w β x y z ≤ Real.exp (-β * minimum (e x y)) := fun z =>
      (hb β h x y z).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ((spec x y).2 z) (neg_nonpos.mpr h)))
    have hh' := integral_mono (finite_integral ν (hw β x y)) (integrable_const _) hh
    simpa using hh'

variable [CompactSpace X] [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def join (ht : ∀ {x y z}, R x y → R y z → R x z)
    (a : Barrier R A) (b : Barrier R B)
    (ha : ∀ β, Regular (A β)) (hb : ∀ β, Regular (B β)) :
    Barrier R (fun β => convolve μ (A β) (B β)) := by
  apply integrated μ (fun x y z => a.cost x z + b.cost z y)
    (fun β x y z => A β x z * B β z y)
  · exact (pair a.continuous continuous_fst.fst continuous_snd).add
      (pair b.continuous continuous_snd continuous_fst.snd)
  · exact fun x y z => add_nonneg (a.nonneg x z) (b.nonneg z y)
  · intro x y z h
    exact ht (a.rigid x z (by linarith only [h,b.nonneg z y,a.nonneg x z]))
      (b.rigid z y (by linarith only [h,b.nonneg z y,a.nonneg x z]))
  · exact fun β x y => (pair (ha β) continuous_const continuous_id).mul
      (pair (hb β) continuous_id continuous_const)
  · exact fun β h x y z => mul_nonneg (a.positive β h x z) (b.positive β h z y)
  · intro β h x y z
    rw [mul_add,Real.exp_add]
    exact mul_le_mul (a.bound β h x z) (b.bound β h z y)
      (b.positive β h z y) (Real.exp_pos _).le

def chained [SecondCountableTopology X] [T2Space X]
    (ht : ∀ {x y z}, R x y → R y z → R x z)
    (a : Barrier R A) (ha : ∀ β, Regular (A β)) :
    (n : ℕ) → Barrier R (fun β => power μ (A β) n)
  | 0 => a
  | n+1 => join μ ht a (chained ht a ha n) ha (fun β => power_regular μ (ha β) n)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty X] in
theorem separate (a : Barrier R A) (F : Cut → X → X)
    (hc : ∀ s, Continuous (F s)) (hx : ∀ x y, ∃ s, ¬ R x (F s y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, ∃ s, δ ≤ a.cost x (F s y) := by
  let f (p : X × X) := ∑ s, a.cost p.1 (F s p.2)
  have he : Continuous f := continuous_finsetSum _ fun s _ =>
    pair a.continuous continuous_fst ((hc s).comp continuous_snd)
  have hp (p : X × X) : 0 < f p := by
    obtain ⟨s,hs⟩ := hx p.1 p.2
    exact Finset.sum_pos' (fun _ _ => a.nonneg _ _)
      ⟨s,Finset.mem_univ _,lt_of_le_of_ne (a.nonneg _ _) (fun eq => hs (a.rigid _ _ eq.symm))⟩
  obtain ⟨d,hd,hu⟩ := isCompact_univ.exists_forall_le' he.continuousOn (fun p _ => hp p)
  refine ⟨d/4,by positivity,fun x y => ?_⟩
  by_contra! h
  have hsum : f (x,y) < ∑ _s : Cut, d/4 := Finset.sum_lt_sum_of_nonempty
    Finset.univ_nonempty (fun s _ => h s)
  have heq : (∑ _s : Cut, d/4) = d := by
    simp [Cut]; ring
  exact (not_lt_of_ge (hu (x,y) (mem_univ _))) (hsum.trans_eq heq)

#print axioms minimum_spec
#print axioms integrated
#print axioms join
#print axioms chained
#print axioms separate
end YangMills.PurityGap.Center
