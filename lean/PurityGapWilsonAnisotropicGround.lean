import PurityGapWilsonAnisotropicPhysical

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace YangMills.PurityGap

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def an_normalizedTrace (P : ℕ) [NeZero P] : ℝ :=
  arPartition g L P β haar / (an_physicalLambda (L := L) haar β hβ 0)^P

theorem an_normalizedTrace_eq (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    an_normalizedTrace (L := L) haar β hβ P =
      ∑' n, (an_physicalLambda (L := L) haar β hβ n /
        an_physicalLambda (L := L) haar β hβ 0)^P := by
  simp_rw [div_pow]
  rw [tsum_div_const, (an_realPhysicalPowerSum (L := L) haar β hβ P hP).2]
  rfl

theorem an_normalizedTrace_summable (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    Summable (fun n => (an_physicalLambda (L := L) haar β hβ n /
        an_physicalLambda (L := L) haar β hβ 0)^P) := by
  simp_rw [div_pow, div_eq_mul_inv]
  exact (an_realPhysicalPowerSum (L := L) haar β hβ P hP).1.mul_right _

theorem an_normalizedTrace_one_le (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    1 ≤ an_normalizedTrace (L := L) haar β hβ P := by
  rw [an_normalizedTrace_eq haar β hβ P hP]
  have h := (an_normalizedTrace_summable (L := L) haar β hβ P hP).le_tsum 0
    (fun n _ => pow_nonneg (div_nonneg (an_physicalLambda_nonneg haar β hβ n)
      (an_physicalLambda_zero_pos haar β hβ).le) P)
  simpa only [div_self (an_physicalLambda_zero_pos haar β hβ).ne', one_pow] using h

theorem an_normalizedTrace_antitone (P Q : ℕ) [NeZero P] [NeZero Q]
    (hP : 2 ≤ P) (hPQ : P ≤ Q) :
    an_normalizedTrace (L := L) haar β hβ Q ≤ an_normalizedTrace (L := L) haar β hβ P := by
  rw [an_normalizedTrace_eq haar β hβ Q (hP.trans hPQ),
      an_normalizedTrace_eq haar β hβ P hP]
  refine (an_normalizedTrace_summable haar β hβ Q (hP.trans hPQ)).tsum_le_tsum
    (fun n => ?_) (an_normalizedTrace_summable haar β hβ P hP)
  have hp := an_physicalLambda_zero_pos (L := L) haar β hβ
  exact pow_le_pow_of_le_one (div_nonneg (an_physicalLambda_nonneg haar β hβ n) hp.le)
    ((div_le_iff₀ hp).2 (by simpa using an_physicalLambda_antitone haar β hβ (Nat.zero_le n))) hPQ

theorem an_logPartition_split (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    Real.log (arPartition g L P β haar) = (P : ℝ) *
      Real.log (an_physicalLambda (L := L) haar β hβ 0) +
      Real.log (an_normalizedTrace (L := L) haar β hβ P) := by
  have hp := an_physicalLambda_zero_pos (L := L) haar β hβ
  have h := an_rectangularWilsonPartition_pos g L P β haar
  rw [an_normalizedTrace, Real.log_div h.ne' (pow_pos hp _).ne', Real.log_pow]
  ring

end

theorem aDefect_le_two (g : GaugeGroup) (p : g.image) : aDefect g p ≤ 2 := by
  have hh : -((g.n+1 : ℕ) : ℝ) ≤ p.val.val.trace.re := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    calc
      _ = ∑ _ : Fin (g.n+1), (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        change (-1 : ℝ) ≤ (p.val.val i i).re
        linarith only [entry_norm_bound_of_unitary p.val.property i i,
          Complex.abs_re_le_norm (p.val.val i i), neg_le_abs (p.val.val i i).re]
  have h := (le_div_iff₀ (show (0 : ℝ) < ((g.n+1 : ℕ) : ℝ) by positivity)).2
    (by simpa using hh : (-1 : ℝ) * ((g.n+1 : ℕ) : ℝ) ≤ p.val.val.trace.re)
  unfold aDefect
  linarith

theorem arEnergy_upper {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ}
    [NeZero M] (U : ARectLinks g.image L M) :
    arEnergy U ≤ (2 * Fintype.card (ASpatial L) * Fintype.card Directions : ℝ) * M := by
  unfold arEnergy
  calc
    _ ≤ ∑ _ : ARectSite L M × Directions, (2 : ℝ) :=
      Finset.sum_le_sum fun _ _ => aDefect_le_two _ _
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, ZMod.card]; ring

theorem an_logPartition_lower (g : GaugeGroup) (L : Fin 3 → ℕ+) (P : ℕ) [NeZero P]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    -(β * (2 * Fintype.card (ASpatial L) * Fintype.card Directions : ℝ)) * P ≤
      Real.log (arPartition g L P β haar) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (ARectSite L P × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (ARectLinks g.image L P) := Pi.opensMeasurableSpace
  let μ : Measure (ARectLinks g.image L P) := Measure.pi fun _ => haar
  have hc : Continuous (arEnergy (g := g) (L := L) (M := P)) := by
    unfold arEnergy
    exact continuous_finsetSum _ fun p _ => (arContinuous_defect g).comp (by unfold arPlaquette; fun_prop)
  have hi : Integrable (fun U : ARectLinks g.image L P => Real.exp (-β * arEnergy U)) μ :=
    (Real.continuous_exp.comp (hc.const_mul (-β))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c : ℝ := -(β * (2 * Fintype.card (ASpatial L) * Fintype.card Directions : ℝ)) * P
  have h : Real.exp c ≤ arPartition g L P β haar := by
    unfold arPartition
    rw [← show (∫ _ : ARectLinks g.image L P, Real.exp c ∂μ) = Real.exp c by simp [μ]]
    refine integral_mono (integrable_const _) hi fun U => Real.exp_le_exp.mpr ?_
    have hh := mul_le_mul_of_nonneg_left (arEnergy_upper U) hβ
    unfold c
    nlinarith only [hh]
  simpa only [Real.log_exp] using Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (Real.exp_pos c))
    (Set.mem_Ioi.mpr ((Real.exp_pos c).trans_le h)) h

private theorem inv_shiftedNat_tendsto :
    Tendsto (fun n : ℕ => (((n+2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

section
variable {g : GaugeGroup} {L : Fin 3 → ℕ+} (haar : Measure g.image)
variable [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

theorem an_logPartition_rate_limit :
    Tendsto (fun n : ℕ => by
      letI : NeZero (n+2) := ⟨by omega⟩
      exact Real.log (arPartition g L (n+2) β haar) / ((n+2 : ℕ) : ℝ))
      atTop (𝓝 (Real.log (an_physicalLambda (L := L) haar β hβ 0))) := by
  let γ := Real.log (an_physicalLambda (L := L) haar β hβ 0)
  let f (n : ℕ) : ℝ := by
    letI : NeZero (n+2) := ⟨by omega⟩
    exact Real.log (arPartition g L (n+2) β haar) / ((n+2 : ℕ) : ℝ)
  let c := Real.log (an_normalizedTrace (L := L) haar β hβ 2)
  change Tendsto f atTop (𝓝 γ)
  have h (n : ℕ) : γ ≤ f n ∧ f n ≤ γ + c * (((n+2 : ℕ) : ℝ))⁻¹ := by
    letI : NeZero (n+2) := ⟨by omega⟩
    have hP : 2 ≤ n + 2 := by omega
    have h0 := an_normalizedTrace_one_le (L := L) haar β hβ (n+2) hP
    have h2 := an_normalizedTrace_antitone (L := L) haar β hβ 2 (n+2) le_rfl hP
    have hp : (0 : ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have hl := Real.log_nonneg h0
    have hu := Real.log_le_log (zero_lt_one.trans_le h0) h2
    have hh : f n = γ + Real.log (an_normalizedTrace (L := L) haar β hβ (n+2)) /
        ((n+2 : ℕ) : ℝ) := by
      unfold f
      rw [an_logPartition_split haar β hβ _ hP, add_div, mul_comm, mul_div_cancel_right₀ _ hp.ne']
    rw [hh]
    exact ⟨le_add_of_nonneg_right (div_nonneg hl hp.le), by
      rw [div_eq_mul_inv]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hp.le)) _⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (f := f) (h := fun n => γ + c * (((n+2 : ℕ) : ℝ))⁻¹)
  · simpa only [mul_zero,add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul inv_shiftedNat_tendsto :
        Tendsto (fun n : ℕ => c * (((n+2 : ℕ) : ℝ))⁻¹) atTop (𝓝 (c*0)))
  · exact fun n => (h n).1
  · exact fun n => (h n).2

theorem an_logLeading_lower :
    -(β * (2 * Fintype.card (ASpatial L) * Fintype.card Directions : ℝ)) ≤
      Real.log (an_physicalLambda (L := L) haar β hβ 0) := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (an_logPartition_rate_limit (L := L) haar β hβ)
  intro n
  letI : NeZero (n+2) := ⟨by omega⟩
  exact (le_div_iff₀ (by positivity)).2 (an_logPartition_lower g L (n+2) β hβ haar)

end

#print axioms an_normalizedTrace_antitone
#print axioms an_logLeading_lower
end YangMills.PurityGap

