import PurityGapWilsonActualCubeEndpoint

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap.ThermalReplay
variable {g : GaugeGroup}
section
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β) {L : Fin 3 → ℕ+}

theorem excited_tail (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    an_normalizedTrace (L := L) haar β hβ P - 1 =
    ∑' i : ℕ, (an_physicalLambda (L := L) haar β hβ (i+1) /
                an_physicalLambda (L := L) haar β hβ 0)^P := by
  let r := an_physicalLambda (L := L) haar β hβ
  have hs := (an_normalizedTrace_summable (L := L) haar β hβ P hP).comp_injective
    (fun _ _ h => Nat.succ.inj h)
  rw [an_normalizedTrace_eq haar β hβ P hP]
  change (∑' i : ℕ, (r i / r 0)^P) - 1 = ∑' i : ℕ, (r (i+1) / r 0)^P
  rw [tsum_eq_zero_add' (f := fun i : ℕ => (r i/r 0)^P) hs,
      div_self (an_physicalLambda_zero_pos (L := L) haar β hβ).ne', one_pow]
  ring

theorem weighted_tail (P Q : ℕ) [NeZero P] [NeZero Q] (hP : 2 ≤ P) (hPQ : P ≤ Q)
    (b : ℝ) (hb : ∀ i : ℕ, an_physicalLambda (L := L) haar β hβ (i+1) /
                       an_physicalLambda (L := L) haar β hβ 0 ≤ b) :
    an_normalizedTrace (L := L) haar β hβ Q - 1 ≤
      b^(Q-P) * (an_normalizedTrace (L := L) haar β hβ P - 1) := by
  let r := an_physicalLambda (L := L) haar β hβ
  let v := fun i : ℕ => r (i+1) / r 0
  have hn (i : ℕ) : 0 ≤ v i := div_nonneg (an_physicalLambda_nonneg haar β hβ _)
    (an_physicalLambda_zero_pos haar β hβ).le
  have hsum (A : ℕ) [NeZero A] (hA : 2 ≤ A) : Summable (fun i => (v i)^A) :=
    (an_normalizedTrace_summable (L := L) haar β hβ A hA).comp_injective
      (fun _ _ h => Nat.succ.inj h)
  rw [excited_tail haar β hβ Q (hP.trans hPQ), excited_tail haar β hβ P hP]
  change (∑' i : ℕ, (v i)^Q) ≤ b^(Q-P) * ∑' i : ℕ, (v i)^P
  rw [← tsum_mul_left]
  refine (hsum Q (hP.trans hPQ)).tsum_le_tsum (fun i => ?_) ((hsum P hP).mul_left _)
  calc
    (v i)^Q = (v i)^(Q-P) * (v i)^P := by rw [← pow_add, Nat.sub_add_cancel hPQ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn i) (hb i) _) (pow_nonneg (hn i) _)

theorem normalized_purity (K : ℕ) [NeZero K] [NeZero (2*K)] :
    arPartition g L (2*K) β haar / arPartition g L K β haar ^ 2 =
      an_normalizedTrace (L := L) haar β hβ (2*K) /
        an_normalizedTrace (L := L) haar β hβ K ^ 2 := by
  let r := an_physicalLambda (L := L) haar β hβ 0
  have hr : r ≠ 0 := (an_physicalLambda_zero_pos haar β hβ).ne'
  unfold an_normalizedTrace
  change _ = (_ / r^(2*K)) / (_ / r^K)^2
  rw [div_pow, ← pow_mul, Nat.mul_comm K 2]
  field_simp [hr]

theorem matched_cube_full_decay (t n : ℕ)
    (hlo : 2*(aLength t).val ≤ (aLength n).val)
    (hbase : aCubeX haar β hβ t ≤ 1/8192) :
    let M := (aLength n).val
    let T := (aLength t).val
    letI : NeZero M := ⟨(aLength n).ne_zero⟩
    an_normalizedTrace (L := aCube n) haar β hβ M - 1 ≤
       Real.exp (-(Real.log (63/32 : ℝ)) / (T:ℝ) * (M:ℝ)) / 4096 := by
  let M := (aLength n).val
  let T := (aLength t).val
  letI : NeZero M := ⟨(aLength n).ne_zero⟩
  let c := -(Real.log (63/32 : ℝ)) / (T:ℝ)
  let b := Real.exp c
  obtain ⟨j,hj,hj'⟩ := exists_nat_dyadic_box T M (aLength t).pos hlo
  let s := aDouble^[j] t
  let D := (aLength s).val
  have he : D = 2^j * T := aLength_iterate t j
  have hd2 : 2 ≤ D := by unfold D aLength; dsimp; omega
  have hDM : 2*D ≤ M := by rw [he]; exact hj
  letI : NeZero D := ⟨by omega⟩
  letI : NeZero (2*D) := ⟨by omega⟩
  have hx := aCube_X_le_64 haar β hβ s n (by change 2*D ≤ M; exact hDM)
      (by change M < 4*D; rw [he]; exact hj')
  have henv := aCube_envelope haar β hβ t hbase j
  have ex : Real.exp (aX haar β hβ (aCube n) s) =
      an_normalizedTrace (L := aCube n) haar β hβ D := by
    change Real.exp (Real.log (an_normalizedTrace (L := aCube n) haar β hβ D)) = _
    exact Real.exp_log (zero_lt_one.trans_le (an_normalizedTrace_one_le haar β hβ D hd2))
  have hbD : b^D = (32/63 : ℝ)^(2^j) := by
    have hT : (T:ℝ) ≠ 0 := by exact_mod_cast (aLength t).ne_zero
    have hBT : b^T = (32/63 : ℝ) := by
      unfold b c
      rw [← Real.exp_nat_mul, show (T:ℝ) * (-(Real.log (63/32 : ℝ)) / (T:ℝ)) =
        -(Real.log (63/32 : ℝ)) by field_simp, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [he, Nat.mul_comm, pow_mul, hBT]
  have hD : an_normalizedTrace (L := aCube n) haar β hβ D - 1 ≤ b^D / 64 := by
    rw [hbD, ← ex]
    apply (sub_le_sub_right (Real.exp_le_exp.mpr hx) 1).trans
    apply henv.trans
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hD0 := sub_nonneg.mpr (an_normalizedTrace_one_le (L := aCube n) haar β hβ D hd2)
  have h2D : an_normalizedTrace (L := aCube n) haar β hβ (2*D) - 1 ≤ b^(2*D) / 4096 := by
    apply (an_normalizedTrace_excitedDoubling (L := aCube n) haar β hβ D hd2).trans
    calc
      _ ≤ (b^D / 64)^2 := pow_le_pow_left₀ hD0 hD _
      _ = _ := by rw [Nat.mul_comm 2 D, pow_mul]; ring
  have hb (i : ℕ) := aCube_ratio_le_exp haar β hβ t n hlo hbase (i+1) (by omega)
  change an_normalizedTrace (L := aCube n) haar β hβ M - 1 ≤ Real.exp (c * (M:ℝ)) / 4096
  calc
    _ ≤ b^(M-2*D) * (an_normalizedTrace (L := aCube n) haar β hβ (2*D) - 1) :=
      weighted_tail haar β hβ _ _ (by omega) hDM b hb
    _ ≤ b^(M-2*D) * (b^(2*D)/4096) :=
      mul_le_mul_of_nonneg_left h2D (pow_nonneg (Real.exp_pos c).le _)
    _ = _ := by rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hDM];
                unfold b; rw [← Real.exp_nat_mul, mul_comm c]

end

/-- The diagonal of the actual periodic family.  The cube input and all changes
of temporal period keep beta, Haar and the spatial box fixed. -/
theorem native_thermal_budget (C : WilsonFamily g) (k p t n : ℕ)
    (hβ : 0 ≤ C.beta k p) (hM : McircleAt C k p (t+2))
    (hlo : 2*(aLength t).val ≤ (aLength n).val)
    (hside : (aLength n).val = (C.period p * C.denominator k).val)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hcut : ((aLength t).val : ℝ) ≤ ((C.denominator k).val : ℝ)*t₀) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    let M := (aLength n).val
    letI : NeZero M := ⟨(aLength n).ne_zero⟩
    rectangularWilsonPartition g M M (C.beta k p) C.haar /
      (an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ 0)^M - 1 ≤
       Real.exp (-(Real.log (63/32 : ℝ) / t₀) * ((C.period p).val:ℝ)) / 4096 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  let M := (aLength n).val
  let D := (C.denominator k).val
  let V := (C.period p).val
  let T := (aLength t).val
  letI : NeZero M := ⟨(aLength n).ne_zero⟩
  have hh := matched_cube_full_decay C.haar (C.beta k p) hβ t n hlo
    (aCubeX_small_of_McircleAt C k p t hβ hM)
  change rectangularWilsonPartition g M M (C.beta k p) C.haar / _ - 1 ≤ _
  rw [← aCubePartition_eq_public g n M]
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hD : 0 < (D:ℝ) := by exact_mod_cast (C.denominator k).pos
  have hV : 0 ≤ (V:ℝ) := by positivity
  have hT : 0 < (T:ℝ) := by exact_mod_cast (aLength t).pos
  have hblocks : M = V*D := hside
  have hh' := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 63/32)) hT hcut
  change -(Real.log (63/32:ℝ)) / (T:ℝ) * (M:ℝ) ≤ -(Real.log (63/32:ℝ)/t₀) * (V:ℝ)
  rw [hblocks, Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_right hh' (mul_nonneg hV hD.le)
  change Real.log (63/32:ℝ) / ((D:ℝ) * t₀) * ((V:ℝ)*(D:ℝ)) ≤ _ at hmul
  have heq : Real.log (63/32:ℝ) / ((D:ℝ)*t₀) * ((V:ℝ)*(D:ℝ)) =
      (Real.log (63/32:ℝ) / t₀) * (V:ℝ) := by field_simp
  rw [heq] at hmul
  simpa only [neg_div, neg_mul] using neg_le_neg hmul

#print axioms native_thermal_budget
#print axioms matched_cube_full_decay
#print axioms excited_tail
#print axioms weighted_tail
#print axioms normalized_purity

end YangMills.PurityGap.ThermalReplay
