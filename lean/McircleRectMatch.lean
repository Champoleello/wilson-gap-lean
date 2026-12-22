import PurityGapPublicAdapterV6
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def rawRectWilsonPartition (g : GaugeGroup) (L M : ℕ) [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U : RectLinks g.image L M, Real.exp (β * (∑ p : RectSite L M × Directions,
    ((rectPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)))
    ∂(Measure.pi fun _ => haar)

theorem rawRectWilsonPartition_eq (g : GaugeGroup) (L M : ℕ) [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) :
    rawRectWilsonPartition g L M β haar =
      Real.exp (β * (Fintype.card Directions : ℝ) * (L : ℝ)^3 * (M : ℝ)) *
      rectangularWilsonPartition g L M β haar := by
  classical
  unfold rawRectWilsonPartition rectangularWilsonPartition
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← Real.exp_add]
  congr 1
  unfold rectangularWilsonEnergy
  rw [Finset.sum_sub_distrib]
  simp [RectSite, Spatial, Fintype.card_fun, ZMod.card]
  ring

theorem rawShiftedPurityCross (g : GaugeGroup) (L P : ℕ) [NeZero L] [NeZero P]
    [NeZero (2*P)] (β c : ℝ) (haar : Measure g.image) :
    rawRectWilsonPartition g L P β haar ^ 2 ≤
        Real.exp c * rawRectWilsonPartition g L (2*P) β haar ↔
      rectangularWilsonPartition g L P β haar ^ 2 ≤
        Real.exp c * rectangularWilsonPartition g L (2*P) β haar := by
  rw [rawRectWilsonPartition_eq,rawRectWilsonPartition_eq]
  let a := β * (Fintype.card Directions : ℝ) * (L : ℝ)^3 * (P : ℝ)
  have he : β * (Fintype.card Directions : ℝ) * (L : ℝ)^3 * ((2*P : ℕ) : ℝ) = a+a := by
    push_cast
    dsimp [a]
    ring
  rw [he, Real.exp_add, mul_pow, pow_two]
  change ((Real.exp a * Real.exp a) * rectangularWilsonPartition g L P β haar ^ 2 ≤
    Real.exp c * ((Real.exp a * Real.exp a) * rectangularWilsonPartition g L (2*P) β haar)) ↔ _
  rw [show Real.exp c * ((Real.exp a * Real.exp a) * rectangularWilsonPartition g L (2*P) β haar) =
      (Real.exp a * Real.exp a) * (Real.exp c * rectangularWilsonPartition g L (2*P) β haar) by ring]
  exact mul_le_mul_iff_right₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))

def McircleAt {g : GaugeGroup} (C : WilsonFamily g) (k p P : ℕ) : Prop :=
  ∃ (_ : NeZero P) (_ : NeZero (2*P)),
    rectangularWilsonPartition g (2*P) P (C.beta k p) C.haar ^ 2 ≤
    Real.exp (1/4097 : ℝ) * rectangularWilsonPartition g (2*P) (2*P) (C.beta k p) C.haar

def McircleAlong {g : GaugeGroup} (C : WilsonFamily g) (t₀ : ℝ) : Prop :=
  0 < t₀ ∧ ∃ p₀, ∀ p ≥ p₀, ∃ k₀, ∀ k ≥ k₀, ∃ P : ℕ,
    3 ≤ P ∧ (P : ℝ) ≤ ((C.denominator k).val : ℝ)*t₀ ∧ McircleAt C k p P

theorem logPurityIffCross {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) :
    2 * Real.log A - Real.log B ≤ c ↔ A^2 ≤ Real.exp c * B := by
  rw [← Real.exp_le_exp, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hA, Real.exp_log hB]
  rw [pow_two, div_le_iff₀ hB]

theorem McircleAt_iff_log {g : GaugeGroup} (C : WilsonFamily g) (k p P : ℕ)
    [NeZero P] [NeZero (2*P)]
    (hA : 0 < rectangularWilsonPartition g (2*P) P (C.beta k p) C.haar)
    (hB : 0 < rectangularWilsonPartition g (2*P) (2*P) (C.beta k p) C.haar) :
    McircleAt C k p P ↔
      2 * Real.log (rectangularWilsonPartition g (2*P) P (C.beta k p) C.haar) -
      Real.log (rectangularWilsonPartition g (2*P) (2*P) (C.beta k p) C.haar) ≤ 1/4097 := by
  rw [logPurityIffCross hA hB]
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · intro h
    exact ⟨inferInstance,inferInstance,h⟩

end YangMills.PurityGap
#print axioms YangMills.PurityGap.rawRectWilsonPartition_eq
#print axioms YangMills.PurityGap.rawShiftedPurityCross

#print axioms YangMills.PurityGap.McircleAt_iff_log
