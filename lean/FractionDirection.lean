import FractionTime
import FractionScalar

/-! Three axis exchanges at lengths Q, 2P and 2Q. The old spatial length
2P is at least 3Q/2. All partition functions are at exactly the same β. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

theorem exchange (L : Fin 3 → ℕ+) (i : Fin 3) (t : ℕ) :
    3 * aX μ β hβ (aStretch L i (aDouble (next t))) (next t) -
    2 * aX μ β hβ (aStretch L i (aDouble (next t))) (aDouble t) ≤
    4 * aX μ β hβ (aStretch L i (aDouble t)) (next t) := by
  let q := next t
  let A := aDouble t
  let B := aDouble q
  have h₀ : 0 < aLengthR q := by unfold aLengthR aLength; positivity
  have h₁ : 3*aLengthR q ≤ 2*aLengthR A := by
    unfold aLengthR aLength
    exact_mod_cast (show 3*(q+2) ≤ 2*(A+2) by unfold q next A aDouble; omega)
  have h₂ : aLengthR A ≤ 2*aLengthR q := by
    unfold aLengthR aLength
    exact_mod_cast (show A+2 ≤ 2*(q+2) by unfold q next A aDouble; omega)
  have e₁ := aStretch_exchange μ β hβ L i q A
  have e₂ := aStretch_exchange μ β hβ L i q (aDouble q)
  have e₃ := aStretch_exchange μ β hβ L i A (aDouble q)
  rw [aLengthR_double] at e₂ e₃
  have hab : A ≤ aDouble q := by unfold A q aDouble next; omega
  exact cancel h₀ h₁ h₂ e₁ e₂ e₃ (aX_nonneg μ β hβ _ _) (aX_nonneg μ β hβ _ _)
    (aX_antitone μ β hβ _ hab) (aX_nonneg μ β hβ _ _)

theorem directional (L : Fin 3 → ℕ+) (i : Fin 3) (t : ℕ) {u r : ℝ}
    (hu : excess μ β hβ (aStretch L i (aDouble t)) (next t) ≤ u)
    (ha : Accept u r) :
    excess μ β hβ (aStretch L i (aDouble (next t))) (next t) ≤ r^2 := by
  let B := aStretch L i (aDouble (next t))
  have ht : next t ≤ aDouble t := by unfold next aDouble; omega
  exact compare hu (aX_nonneg μ β hβ _ _) (aX_antitone μ β hβ B ht)
    (powers μ β hβ B (next t) (aDouble t) 2 3 ht (by omega) (by unfold next aDouble; omega))
    (exchange μ β hβ L i t) ha

#print axioms exchange
#print axioms directional
end YangMills.PurityGap.Fraction
