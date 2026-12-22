import PurityGapWilsonActualElongation
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

theorem an_normalizedTrace_excitedDoubling {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (β : ℝ) (hβ : 0 ≤ β) (P : ℕ) [NeZero P] [NeZero (2*P)] (hP : 2 ≤ P) :
    an_normalizedTrace (L := L) haar β hβ (2*P) - 1 ≤
      (an_normalizedTrace (L := L) haar β hβ P - 1)^2 := by
  let r := an_physicalLambda (L := L) haar β hβ
  let a := fun i : ℕ => (r (i+1) / r 0)^P
  have hr0 : 0 < r 0 := an_physicalLambda_zero_pos haar β hβ
  have hs (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
      Summable (fun i => (r i / r 0)^M) := by
    simp_rw [div_pow, div_eq_mul_inv]
    exact (an_realPhysicalPowerSum (L := L) haar β hβ M hM).1.mul_right _
  have ht : Summable a := (hs P hP).comp_injective (fun _ _ h => Nat.succ.inj h)
  have he (i : ℕ) : (r (i+1)/r 0)^(2*P) = (a i)^2 := by
    unfold a
    rw [show 2*P = P*2 by omega, pow_mul]
  have ht₂ : Summable (fun i => (r (i+1)/r 0)^(2*P)) :=
    (hs (2*P) (by omega)).comp_injective (fun _ _ h => Nat.succ.inj h)
  have hta : Summable (fun i => (a i)^2) := by simpa only [he] using ht₂
  have h0 (i : ℕ) : 0 ≤ a i :=
    pow_nonneg (div_nonneg (an_physicalLambda_nonneg haar β hβ _) hr0.le) _
  have hhead (M : ℕ) : (r 0 / r 0)^M = 1 := by rw [div_self hr0.ne', one_pow]
  have hp1 : an_normalizedTrace (L := L) haar β hβ P - 1 = ∑' i, a i := by
    rw [an_normalizedTrace_eq haar β hβ P hP]
    have hsplit : (∑' i, (r i / r 0)^P) = (r 0 / r 0)^P + ∑' i, a i :=
      tsum_eq_zero_add' (f := fun i => (r i / r 0)^P) ht
    rw [hsplit, hhead]
    ring
  have hp2 : an_normalizedTrace (L := L) haar β hβ (2*P) - 1 = ∑' i, (a i)^2 := by
    rw [an_normalizedTrace_eq haar β hβ (2*P) (by omega)]
    have hsplit : (∑' i, (r i / r 0)^(2*P)) =
        (r 0 / r 0)^(2*P) + ∑' i, (r (i+1) / r 0)^(2*P) :=
      tsum_eq_zero_add' (f := fun i => (r i / r 0)^(2*P)) ht₂
    rw [hsplit, hhead]
    simp_rw [he]
    ring
  rw [hp1, hp2]
  exact temporalExcited_doubling h0 ht hta



section
variable {g : GaugeGroup}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def aDouble (t : ℕ) : ℕ := 2*t+2
def aCube (p : ℕ) : Fin 3 → ℕ+ := ![aLength p,aLength p,aLength p]
def aCubeX (t : ℕ) : ℝ := aX haar β hβ (aCube (aDouble t)) t

theorem aLength_double (t : ℕ) : (aLength (aDouble t)).val = 2 * (aLength t).val := by
  unfold aLength aDouble; dsimp; omega

theorem aLengthR_double (t : ℕ) : aLengthR (aDouble t) = 2 * aLengthR t := by
  unfold aLengthR; rw [aLength_double, Nat.cast_mul]; norm_num

theorem aCube_comparison (t : ℕ) :
    aX haar β hβ (aCube (aDouble (aDouble t))) t ≤ 64 * aCubeX haar β hβ t := by
  have hh := aVolume_elongation haar β hβ t (aDouble t)
    (aDouble (aDouble t)) (aDouble (aDouble t)) (aDouble (aDouble t))
    (by unfold aDouble; omega) (by unfold aDouble; omega)
    (by unfold aDouble; omega) (by unfold aDouble; omega)
  change _ ≤ _ * aCubeX haar β hβ t at hh
  change _ ≤ _
  simp only [aLengthR_double] at hh
  have hp : aLengthR t ≠ 0 := by unfold aLengthR aLength; positivity
  have he : (2 * (2 * aLengthR t) * (2 * (2 * aLengthR t)) * (2 * (2 * aLengthR t))) /
      (2 * aLengthR t - aLengthR t)^3 = 64 := by
    have e : 2 * aLengthR t - aLengthR t = aLengthR t := by ring
    rw [e]
    field_simp [hp]
    ring
  simpa only [he, aCube] using hh

theorem aX_doubling (L : Fin 3 → ℕ+) (t : ℕ) :
    Real.exp (aX haar β hβ L (aDouble t)) - 1 ≤ (Real.exp (aX haar β hβ L t) - 1)^2 := by
  letI : NeZero (t+2) := ⟨by omega⟩
  letI : NeZero (2*(t+2)) := ⟨by omega⟩
  letI : NeZero (aDouble t+2) := ⟨by unfold aDouble; omega⟩
  have e (u : ℕ) [NeZero (u+2)] :
      Real.exp (aX haar β hβ L u) = an_normalizedTrace (L := L) haar β hβ (u+2) := by
    unfold aX
    rw [Real.exp_log (zero_lt_one.trans_le (an_normalizedTrace_one_le haar β hβ _ (by omega)))]
  rw [e, e]
  have h := an_normalizedTrace_excitedDoubling (L := L) haar β hβ (t+2) (by omega)
  have he : aDouble t+2 = 2*(t+2) := by unfold aDouble; omega
  have hN (p q : ℕ) [NeZero p] [NeZero q] (eq : p = q) :
      an_normalizedTrace (L := L) haar β hβ p = an_normalizedTrace (L := L) haar β hβ q := by
    subst q
    rfl
  rw [hN _ _ he]
  exact h

theorem aCube_step (t : ℕ) :
    aCubeX haar β hβ (aDouble t) ≤ (Real.exp (64*aCubeX haar β hβ t) - 1)^2 := by
  let L := aCube (aDouble (aDouble t))
  exact dyadic_cube_step_from_volume (aX_nonneg haar β hβ _ _)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (aX_nonneg haar β hβ L t)))
    (aCube_comparison haar β hβ t) rfl (aX_doubling haar β hβ L t)
    (by
      change aX haar β hβ L (aDouble t) ≤ Real.exp (aX haar β hβ L (aDouble t)) - 1
      linarith only [Real.add_one_le_exp (aX haar β hβ L (aDouble t))])

theorem aCube_envelope (t : ℕ) (hbase : aCubeX haar β hβ t ≤ 1/8192) :
    ∀ j, Real.exp (64 * aCubeX haar β hβ (aDouble^[j] t)) - 1 ≤
      ((32/63 : ℝ)^(2^j))/(64*127/126) := by
  apply dyadic_arithmetic_ascent (fun j => aCubeX haar β hβ (aDouble^[j] t))
    (fun _ => aX_nonneg haar β hβ _ _) (by simpa using hbase)
  intro j
  rw [Function.iterate_succ_apply']
  exact aCube_step haar β hβ _

end

#print axioms aCube_comparison
#print axioms aCube_step
#print axioms aCube_envelope
end YangMills.PurityGap

