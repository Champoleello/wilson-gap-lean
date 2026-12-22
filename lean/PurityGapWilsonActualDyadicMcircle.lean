import PurityGapWilsonActualDyadic
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

theorem aCubePartition_eq_public (g : GaugeGroup) (s P : ℕ) [NeZero P]
    (β : ℝ) (haar : Measure g.image) :
    arPartition g (aCube s) P β haar =
      rectangularWilsonPartition g (aLength s).val P β haar := by
  have he : aCube s = fun _ : Fin 3 => aLength s := by
    funext j; fin_cases j <;> rfl
  rw [he]
  rfl

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

theorem an_wilsonPurityUpper (P : ℕ) [NeZero P] [NeZero (2*P)] (hP : 2 ≤ P) :
    let ψ := 2 * Real.log (arPartition g L P β haar) -
      Real.log (arPartition g L (2*P) β haar)
    let X := Real.log (an_normalizedTrace (L := L) haar β hβ P)
    Real.exp (-ψ) ≤ Real.exp (-X) ∧
      Real.exp (-ψ) ≤ (Real.exp (-X))^2 + (1 - Real.exp (-X))^2 := by
  dsimp only
  let a := arPartition g L P β haar
  let b := arPartition g L (2*P) β haar
  let r := an_physicalLambda (L := L) haar β hβ
  let p := fun n => r n^P / a
  have ha : 0 < a := an_rectangularWilsonPartition_pos g L P β haar
  have hb : 0 < b := an_rectangularWilsonPartition_pos g L (2*P) β haar
  have hr0 : 0 < r 0 := an_physicalLambda_zero_pos haar β hβ
  have hpa := an_realPhysicalPowerSum (L := L) haar β hβ P hP
  have hpb := an_realPhysicalPowerSum (L := L) haar β hβ (2*P) (by omega)
  have he2 (n : ℕ) : (p n)^2 = r n^(2*P) / a^2 := by
    unfold p
    rw [div_pow, ← pow_mul, Nat.mul_comm P 2]
  have hp : Summable p := by
    simpa only [p, div_eq_mul_inv] using hpa.1.mul_right a⁻¹
  have hp2 : Summable (fun n => (p n)^2) := by
    simp_rw [he2, div_eq_mul_inv]
    exact hpb.1.mul_right _
  have hs : (∑' n, p n) = 1 := by
    unfold p
    rw [tsum_div_const]
    have hh : (∑' n, r n^P) = a := hpa.2
    rw [hh, div_self ha.ne']
  have hs2 : (∑' n, (p n)^2) = b / a^2 := by
    simp_rw [he2]
    have hh : (∑' n, r n^(2*P)) = b := hpb.2
    rw [tsum_div_const, hh]
  have hbound := realPurityBounds p hp hp2
    (fun n => div_nonneg (pow_nonneg (an_physicalLambda_nonneg haar β hβ n) _) ha.le)
    (fun n => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (an_physicalLambda_nonneg haar β hβ n)
        (an_physicalLambda_antitone haar β hβ (Nat.zero_le n)) _) ha.le)
    hs
  rw [hs2] at hbound
  have hψ : Real.exp (-(2 * Real.log a - Real.log b)) = b / a^2 := by
    rw [show -(2 * Real.log a - Real.log b) = Real.log b - (Real.log a + Real.log a) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_log hb, pow_two]
  have hX : Real.exp (-Real.log (an_normalizedTrace (L := L) haar β hβ P)) = p 0 := by
    unfold an_normalizedTrace
    change Real.exp (-Real.log (a / r 0^P)) = r 0^P / a
    rw [Real.exp_neg, Real.exp_log (div_pos ha (pow_pos hr0 _)), inv_div]
  rw [hX, show 2 * Real.log (arPartition g L P β haar) -
      Real.log (arPartition g L (2*P) β haar) = 2 * Real.log a - Real.log b from rfl, hψ]
  exact hbound

theorem an_wilsonNormalizedTrace_log_le_of_purity (P : ℕ) [NeZero P] [NeZero (2*P)]
    (hP : 2 ≤ P)
    (hψ : 2 * Real.log (arPartition g L P β haar) -
      Real.log (arPartition g L (2*P) β haar) ≤ 1/4097) :
    Real.log (an_normalizedTrace (L := L) haar β hβ P) ≤ 1/8192 :=
  scalarConversion hψ (an_wilsonPurityUpper (L := L) haar β hβ P hP).1
    (an_wilsonPurityUpper (L := L) haar β hβ P hP).2


end

theorem aCubeX_small_of_McircleAt {g : GaugeGroup} (C : WilsonFamily g)
    (k p t : ℕ) (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p (t+2)) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    aCubeX C.haar (C.beta k p) hβ t ≤ 1/8192 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  letI : NeZero (t+2) := ⟨by omega⟩
  letI : NeZero (2*(t+2)) := ⟨by omega⟩
  have ha := rectangularWilsonPartition_pos g (2*(t+2)) (t+2) (C.beta k p) C.haar
  have hb := rectangularWilsonPartition_pos g (2*(t+2)) (2*(t+2)) (C.beta k p) C.haar
  apply an_wilsonNormalizedTrace_log_le_of_purity C.haar (C.beta k p) hβ (t+2) (by omega)
  have hEq (u v n : ℕ) [NeZero u] [NeZero v] [NeZero n] (he : u = v) :
      rectangularWilsonPartition g u n (C.beta k p) C.haar =
        rectangularWilsonPartition g v n (C.beta k p) C.haar := by subst v; rfl
  rw [aCubePartition_eq_public, aCubePartition_eq_public,
    hEq _ _ (t+2) (aLength_double t), hEq _ _ (2*(t+2)) (aLength_double t)]
  exact (McircleAt_iff_log C k p (t+2) ha hb).mp hM

theorem McircleAt_actual_dyadic_envelope {g : GaugeGroup} (C : WilsonFamily g)
    (k p t : ℕ) (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p (t+2)) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    ∀ j, Real.exp (64 * aCubeX C.haar (C.beta k p) hβ (aDouble^[j] t)) - 1 ≤
      ((32/63 : ℝ)^(2^j))/(64*127/126) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  exact aCube_envelope C.haar (C.beta k p) hβ t (aCubeX_small_of_McircleAt C k p t hβ hM)

#print axioms McircleAt_actual_dyadic_envelope
end YangMills.PurityGap

