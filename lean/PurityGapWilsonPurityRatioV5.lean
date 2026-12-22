import PurityGapWilsonHaarBiV2

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

theorem realPurityBounds (p : ℕ → ℝ) (hp : Summable p)
    (hp2 : Summable (fun n => (p n)^2)) (h0 : ∀ n, 0 ≤ p n)
    (hmax : ∀ n, p n ≤ p 0) (hs : (∑' n, p n) = 1) :
    (∑' n, (p n)^2) ≤ p 0 ∧ (∑' n, (p n)^2) ≤ (p 0)^2 + (1 - p 0)^2 := by
  constructor
  · have hh := hp2.tsum_le_tsum (fun n => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (hmax n) (h0 n))
      (hp.mul_left (p 0))
    rwa [hp.tsum_mul_left, hs, mul_one] at hh
  · have ht : Summable (fun n => p (n+1)) :=
      hp.comp_injective (fun _ _ h => Nat.succ.inj h)
    have ht2 : Summable (fun n => (p (n+1))^2) :=
      hp2.comp_injective (fun _ _ h => Nat.succ.inj h)
    have htail : (∑' n, p (n+1)) = 1 - p 0 := by
      apply (eq_sub_iff_add_eq).2
      rw [add_comm, ← tsum_eq_zero_add' ht]
      exact hs
    have htailbound (n : ℕ) : p (n+1) ≤ 1 - p 0 := by
      rw [← htail]
      exact ht.le_tsum n (fun n _ => h0 (n+1))
    have hh := ht2.tsum_le_tsum (fun n => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (htailbound n) (h0 (n+1)))
      (ht.mul_left (1-p 0))
    rw [ht.tsum_mul_left, htail, ← pow_two] at hh
    calc
      (∑' n, (p n)^2) = (p 0)^2 + ∑' n, (p (n+1))^2 :=
        tsum_eq_zero_add' (f := fun n => (p n)^2) ht2
      _ ≤ _ := by linarith only [hh]

section
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def wilsonNormalizedTrace (P : ℕ) [NeZero P] : ℝ :=
  rectangularWilsonPartition g L P β haar / (physicalLambda (L := L) haar β hβ 0)^P

theorem wilsonNormalizedTrace_eq (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    wilsonNormalizedTrace (L := L) haar β hβ P =
      ∑' n, (physicalLambda (L := L) haar β hβ n / physicalLambda (L := L) haar β hβ 0)^P := by
  have he := realPhysicalPowerSum (L := L) haar β hβ P hP
  simp_rw [div_pow]
  rw [tsum_div_const, he.2]
  rfl

theorem wilsonPurityUpper (P : ℕ) [NeZero P] [NeZero (2*P)] (hP : 2 ≤ P) :
    let ψ := 2 * Real.log (rectangularWilsonPartition g L P β haar) -
      Real.log (rectangularWilsonPartition g L (2*P) β haar)
    let X := Real.log (wilsonNormalizedTrace (L := L) haar β hβ P)
    Real.exp (-ψ) ≤ Real.exp (-X) ∧
      Real.exp (-ψ) ≤ (Real.exp (-X))^2 + (1 - Real.exp (-X))^2 := by
  dsimp only
  let a := rectangularWilsonPartition g L P β haar
  let b := rectangularWilsonPartition g L (2*P) β haar
  let r := physicalLambda (L := L) haar β hβ
  let p := fun n => r n^P / a
  have ha : 0 < a := rectangularWilsonPartition_pos g L P β haar
  have hb : 0 < b := rectangularWilsonPartition_pos g L (2*P) β haar
  have hr0 : 0 < r 0 := physicalLambda_zero_pos haar β hβ
  have hpa := realPhysicalPowerSum (L := L) haar β hβ P hP
  have hpb := realPhysicalPowerSum (L := L) haar β hβ (2*P) (by omega)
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
    (fun n => div_nonneg (pow_nonneg (physicalLambda_nonneg haar β hβ n) _) ha.le)
    (fun n => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (physicalLambda_nonneg haar β hβ n)
        (physicalLambda_antitone haar β hβ (Nat.zero_le n)) _) ha.le)
    hs
  rw [hs2] at hbound
  have hψ : Real.exp (-(2 * Real.log a - Real.log b)) = b / a^2 := by
    rw [show -(2 * Real.log a - Real.log b) = Real.log b - (Real.log a + Real.log a) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_log hb, pow_two]
  have hX : Real.exp (-Real.log (wilsonNormalizedTrace (L := L) haar β hβ P)) = p 0 := by
    unfold wilsonNormalizedTrace
    change Real.exp (-Real.log (a / r 0^P)) = r 0^P / a
    rw [Real.exp_neg, Real.exp_log (div_pos ha (pow_pos hr0 _)), inv_div]
  rw [hX, show 2 * Real.log (rectangularWilsonPartition g L P β haar) -
      Real.log (rectangularWilsonPartition g L (2*P) β haar) = 2 * Real.log a - Real.log b from rfl, hψ]
  exact hbound

theorem wilsonNormalizedTrace_log_le_of_purity (P : ℕ) [NeZero P] [NeZero (2*P)]
    (hP : 2 ≤ P)
    (hψ : 2 * Real.log (rectangularWilsonPartition g L P β haar) -
      Real.log (rectangularWilsonPartition g L (2*P) β haar) ≤ 1/4097) :
    Real.log (wilsonNormalizedTrace (L := L) haar β hβ P) ≤ 1/8192 :=
  scalarConversion hψ (wilsonPurityUpper (L := L) haar β hβ P hP).1
    (wilsonPurityUpper (L := L) haar β hβ P hP).2

end

theorem McircleAt_logNormalizedTrace_le {g : GaugeGroup} (C : WilsonFamily g)
    (k p P : ℕ) (hP : 2 ≤ P) [NeZero P] [NeZero (2*P)]
    (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p P) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    Real.log (wilsonNormalizedTrace (L := 2*P) C.haar (C.beta k p) hβ P) ≤ 1/8192 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  have ha := rectangularWilsonPartition_pos g (2*P) P (C.beta k p) C.haar
  have hb := rectangularWilsonPartition_pos g (2*P) (2*P) (C.beta k p) C.haar
  exact wilsonNormalizedTrace_log_le_of_purity C.haar (C.beta k p) hβ P hP
    ((McircleAt_iff_log C k p P ha hb).mp hM)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonNormalizedTrace_eq
#print axioms YangMills.PurityGap.wilsonPurityUpper
#print axioms YangMills.PurityGap.realPurityBounds
#print axioms YangMills.PurityGap.McircleAt_logNormalizedTrace_le

