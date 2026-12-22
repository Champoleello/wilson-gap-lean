import CenterSeparation
import CenterCycle
import Mathlib.Algebra.QuadraticDiscriminant

/-! A loss in the ratio of square masses. The argument uses four shifts:
the identity and three independent centre flips. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

omit [SecondCountableTopology X] [T2Space X] in
theorem cs {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ x, u x * v x ∂μ)^2 ≤ (∫ x, (u x)^2 ∂μ) * (∫ x, (v x)^2 ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, (u x)^2 ∂μ) * (t*t) +
      (2*(∫ x, u x * v x ∂μ))*t + ∫ x, (v x)^2 ∂μ := by
    let a (x : X) := (u x)^2 * (t*t)
    let b (x : X) := (2*t) * (u x * v x)
    let c (x : X) := (v x)^2
    have ha := finite_integral μ (f := a) ((hu.pow 2).mul continuous_const)
    have hb := finite_integral μ (f := b) (continuous_const.mul (hu.mul hv))
    have hc := finite_integral μ (f := c) (hv.pow 2)
    have hp : (0:ℝ) ≤ ∫ x, a x + b x + c x ∂μ := by
      apply integral_nonneg
      intro x
      dsimp [a,b,c]
      linarith only [sq_nonneg (u x*t + v x)]
    have hab : Integrable (fun x => a x + b x) μ := ha.add hb
    rw [integral_add hab hc, integral_add ha hb] at hp
    unfold a b c at hp
    rw [integral_mul_const, integral_const_mul] at hp
    linarith only [hp]
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith only [hh]

omit [T2Space X] in
theorem mass_prod {A : Kernel X} (ha : Regular A) :
    (∫ p : X × X, (A p.1 p.2)^2 ∂(μ.prod μ)) = squareMass μ A :=
  integral_prod _ (finite_integral (μ.prod μ) (ha.pow 2))

omit [T2Space X] in
theorem mass_shift {A : Kernel X} (ha : Regular A) {F : X → X}
    (hc : Continuous F) (hp : MeasurePreserving F μ μ) :
    (∫ p : X × X, (A p.1 (F p.2))^2 ∂(μ.prod μ)) = squareMass μ A := by
  have he : Continuous (fun p : X × X => (A p.1 (F p.2))^2) :=
    (pair ha continuous_fst (hc.comp continuous_snd)).pow 2
  rw [integral_prod _ (finite_integral (μ.prod μ) he)]
  apply integral_congr_ae
  filter_upwards with x
  exact invariant_integral μ hp (f := fun y => (A x y)^2)
    ((pair ha continuous_const continuous_id).pow 2)

theorem one_small (v : Cut → ℝ) (M E : ℝ) (h : ∀ s, v s ≤ M) (he : ∃ s, v s ≤ E) :
    ∑ s, v s ≤ 3*M + E := by
  classical
  obtain ⟨s,hs⟩ := he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
  apply add_le_add _ hs
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset Cut).erase s, M := Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ s)]
      norm_num [Cut]

theorem mass_loss {A : Kernel X} (ha : Regular A) (hs : ∀ x y, A x y = A y x)
    (F : Cut → X → X) (hc : ∀ s, Continuous (F s))
    (hp : ∀ s, MeasurePreserving (F s) μ μ)
    (hinv : ∀ s x y, A (F s x) (F s y) = A x y)
    (E : ℝ) (hsmall : ∀ x y, ∃ s, (convolve μ A A x (F s y))^2 ≤ E) :
    4 * squareMass μ (convolve μ A A) ≤ 3 * (squareMass μ A)^2 + E := by
  let B := convolve μ A A
  let d (x : X) := B x x
  have hb : Regular B := convolve_regular μ ha ha
  have hd : Continuous d := pair hb continuous_id continuous_id
  have hd' (x : X) : d x = ∫ y, (A x y)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    rw [hs y x,pow_two]
  have hi (s : Cut) (y : X) : d (F s y) = d y := by
    exact power_invariant μ ha (hp s) (hinv s) 1 y y
  have hmass : (∫ x, d x ∂μ) = squareMass μ A := by simp_rw [hd']; rfl
  let v (s : Cut) (p : X × X) := (B p.1 (F s p.2))^2
  have hv (s : Cut) : Continuous (v s) :=
    (pair hb continuous_fst ((hc s).comp continuous_snd)).pow 2
  have hu (p : X × X) : ∑ s, v s p ≤ 3 * (d p.1 * d p.2) + E := by
    refine one_small _ _ _ (fun s => ?_) (hsmall p.1 p.2)
    have hcs := cs μ (u := A p.1) (v := fun z => A z (F s p.2))
      (pair ha continuous_const continuous_id) (pair ha continuous_id continuous_const)
    have hr : (∫ z, (A z (F s p.2))^2 ∂μ) = d p.2 := by
      conv_rhs => rw [← hi s,hd']
      apply integral_congr_ae
      filter_upwards with z
      rw [hs z _]
    rw [hr,← hd'] at hcs
    exact hcs
  have hbound : Continuous (fun p : X × X => (3:ℝ) * (d p.1 * d p.2)) :=
    continuous_const.mul ((hd.comp continuous_fst).mul (hd.comp continuous_snd))
  have h := integral_mono (finite_integral (μ.prod μ) (continuous_finsetSum _
      (fun i _ => hv i))) (finite_integral (μ.prod μ) (hbound.add continuous_const)) hu
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ (fun s _ => finite_integral _ (hv s)),
      integral_add (finite_integral _ hbound) (integrable_const _),
      integral_const_mul,integral_prod_mul,hmass,integral_const] at h
  have eq (s : Cut) : (∫ p, v s p ∂(μ.prod μ)) = squareMass μ B :=
    mass_shift μ hb (hc s) (hp s)
  simp_rw [eq] at h
  norm_num [Cut,pow_two] at h ⊢
  exact h

#print axioms cs
#print axioms mass_loss
end YangMills.PurityGap.Center
