import CenterMass
import Mathlib.MeasureTheory.Measure.OpenPos

/-! For every fixed positive integer P we eventually lose at least 1/8
in Z(4P) / Z(2P)^2. The threshold may depend on the whole finite geometry. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def SubexpLower (Z : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ β : ℝ, 0 ≤ β → d * Real.exp (-β*ε) ≤ Z β

theorem subexp {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [Measure.IsOpenPosMeasure ν]
    (E : Y → ℝ) (hc : Continuous E) (y : Y) (hz : E y = 0) :
    SubexpLower (fun β => ∫ x, Real.exp (-β*E x) ∂ν) := by
  intro ε he
  let s := {x | E x < ε}
  have ho : IsOpen s := isOpen_lt hc continuous_const
  have hp := ho.measure_pos ν (show s.Nonempty from ⟨y,hz.trans_lt he⟩)
  have hd : 0 < ν.real s := ENNReal.toReal_pos hp.ne' (measure_ne_top ν s)
  refine ⟨ν.real s,hd,fun β hb => ?_⟩
  have hi := finite_integral ν (f := fun x => Real.exp (-β * E x))
    (Real.continuous_exp.comp (hc.const_mul _))
  apply le_trans _ (setIntegral_le_integral (s := s) hi
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)))
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn ho.measurableSet
  exact fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_of_lt hx) (neg_nonpos.mpr hb))

theorem dominated {Z : ℝ → ℝ} (h : SubexpLower Z) (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B, (Real.exp (-β*δ))^2 < (Z β)^2/2 := by
  obtain ⟨d,hp,hz⟩ := h (δ/2) (by linarith)
  let a := Real.log (d^2/2)
  refine ⟨max 0 ((1-a)/δ),le_max_left _ _,fun β hβ => ?_⟩
  have hb : 0 ≤ β := (le_max_left _ _).trans hβ
  have hl := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hβ)
  have he : Real.exp (-β*δ) < d^2/2 :=
    (Real.exp_lt_exp.mpr (by linarith only [hl] : -β*δ < a)).trans_eq (Real.exp_log (by positivity))
  have hs := pow_le_pow_left₀ (by positivity) (hz β hb) 2
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,show -β*(δ/2)+ -β*(δ/2) = -β*δ by ring] at hs
  linarith only [hs,mul_lt_mul_of_pos_right he (Real.exp_pos (-β*δ))]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] [Nonempty X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {R : X → X → Prop} {A : ℝ → Kernel X}

theorem loss (ht : ∀ {x y z}, R x y → R y z → R x z)
    (a : Barrier R A) (ha : ∀ β, Regular (A β))
    (hs : ∀ β x y, A β x y = A β y x)
    (F : Cut → X → X) (hc : ∀ s, Continuous (F s))
    (hp : ∀ s, MeasurePreserving (F s) μ μ)
    (hinv : ∀ β s x y, A β (F s x) (F s y) = A β x y)
    (hx : ∀ x y, ∃ s, ¬ R x (F s y)) (n : ℕ)
    (hz : SubexpLower (fun β => loop μ (A β) (2*(n+1)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B,
      loop μ (A β) (2*(2*(n+1))) < (7/8:ℝ) * (loop μ (A β) (2*(n+1)))^2 := by
  let b := chained μ (R := R) ht a ha n
  let K (β : ℝ) := power μ (A β) n
  have hk (β : ℝ) : Regular (K β) := power_regular μ (ha β) n
  let c := join μ (R := R) ht b b hk hk
  obtain ⟨δ,hd,hδ⟩ := separate c F hc hx
  obtain ⟨B,hB,hdom⟩ := dominated hz δ hd
  refine ⟨B,hB,fun β hβ => ?_⟩
  have hb := hB.trans hβ
  have hsmall (x y : X) : ∃ s, (convolve μ (K β) (K β) x (F s y))^2 ≤
      (Real.exp (-β*δ))^2 := by
    obtain ⟨s,hs'⟩ := hδ x y
    refine ⟨s,pow_le_pow_left₀ (c.positive β hb _ _) ?_ 2⟩
    exact (c.bound β hb _ _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs' (neg_nonpos.mpr hb)))
  have hb' := mass_loss μ (hk β) (power_symm μ (ha β) (hs β) n) F hc hp
    (fun s => power_invariant μ (ha β) (hp s) (hinv β s) n) _ hsmall
  have he := hdom β hβ
  rw [loop_even μ (ha β) (hs β) n] at he ⊢
  rw [show 2*(2*(n+1))=2*((n+n+1)+1) by omega,loop_even μ (ha β) (hs β),
    power_add μ (ha β)]
  unfold K at hb'
  linarith only [he,hb']

#print axioms subexp
#print axioms dominated
#print axioms loss
end YangMills.PurityGap.Center
