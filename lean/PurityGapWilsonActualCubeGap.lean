import PurityGapWilsonActualDyadicMcircle
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

theorem aLength_iterate (t j : ℕ) :
    (aLength (aDouble^[j] t)).val = 2^j * (aLength t).val := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', aLength_double, ih, pow_succ']; ring

theorem exists_nat_dyadic_box (T N : ℕ) (hT : 0 < T) (h : 2*T ≤ N) :
    ∃ j : ℕ, 2*(2^j*T) ≤ N ∧ N < 4*(2^j*T) := by
  have hex : ∃ j : ℕ, N < 4*(2^j*T) := by
    refine ⟨N, ?_⟩
    have hh : N < (2:ℕ)^N := Nat.lt_pow_self (by decide)
    exact hh.trans_le (by nlinarith only [Nat.one_le_iff_ne_zero.mpr hT.ne', Nat.zero_le (2^N : ℕ)])
  let j := Nat.find hex
  refine ⟨j, ?_, Nat.find_spec hex⟩
  cases hj : j with
  | zero => simpa using h
  | succ k =>
    have hk : k < Nat.find hex := by change k < j; omega
    have hh : 4*(2^k*T) ≤ N := Nat.le_of_not_gt (Nat.find_min hex hk)
    convert hh using 1
    rw [pow_succ']
    ring

section
variable {g : GaugeGroup}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

theorem aCube_X_le_64 (t n : ℕ)
    (hlo : 2*(aLength t).val ≤ (aLength n).val)
    (hhi : (aLength n).val < 4*(aLength t).val) :
    aX haar β hβ (aCube n) t ≤ 64 * aCubeX haar β hβ t := by
  have hidx : aDouble t ≤ n := by unfold aLength aDouble at *; dsimp at *; omega
  have h := aVolume_elongation haar β hβ t (aDouble t) n n n
    (by unfold aDouble; omega) hidx hidx hidx
  change aX haar β hβ (aCube n) t ≤ _ * aCubeX haar β hβ t at h
  have hA : 0 < aLengthR t := by unfold aLengthR aLength; positivity
  have hB : 0 ≤ aLengthR n := by unfold aLengthR; positivity
  have hN : aLengthR n ≤ 4*aLengthR t := by
    unfold aLengthR
    exact_mod_cast hhi.le
  have hh : (aLengthR n * aLengthR n * aLengthR n) /
      (aLengthR (aDouble t)-aLengthR t)^3 ≤ 64 := by
    rw [aLengthR_double, show 2*aLengthR t - aLengthR t = aLengthR t by ring]
    apply (div_le_iff₀ (pow_pos hA _)).2
    have he := pow_le_pow_left₀ hB hN 3
    nlinarith only [he]
  exact h.trans (mul_le_mul_of_nonneg_right hh (aX_nonneg haar β hβ _ _))

theorem aRatio_one_pow_le_excited (L : Fin 3 → ℕ+) (P : ℕ) [NeZero P] (hP : 2 ≤ P) :
    (an_physicalLambda (L := L) haar β hβ 1 / an_physicalLambda (L := L) haar β hβ 0)^P ≤
      an_normalizedTrace (L := L) haar β hβ P - 1 := by
  let r := an_physicalLambda (L := L) haar β hβ
  have hs := (an_normalizedTrace_summable (L := L) haar β hβ P hP).comp_injective
    (fun _ _ h => Nat.succ.inj h)
  let a := fun i : ℕ => (r (i+1) / r 0)^P
  have ht : Summable a := hs
  have hsplit : (∑' i : ℕ, (r i / r 0)^P) = (r 0 / r 0)^P + ∑' i, a i :=
    tsum_eq_zero_add' (f := fun i => (r i / r 0)^P) ht
  have hhead : (r 0 / r 0)^P = 1 := by rw [div_self (an_physicalLambda_zero_pos haar β hβ).ne',one_pow]
  rw [an_normalizedTrace_eq haar β hβ P hP]
  change a 0 ≤ (∑' i : ℕ, (r i / r 0)^P) - 1
  rw [hsplit,hhead,add_sub_cancel_left]
  exact ht.le_tsum 0 fun i _ => pow_nonneg (div_nonneg (an_physicalLambda_nonneg haar β hβ (i+1))
    (an_physicalLambda_zero_pos haar β hβ).le) P

theorem aCube_firstRatio_pow (t n : ℕ) (hlo : 2*(aLength t).val ≤ (aLength n).val)
    (hbase : aCubeX haar β hβ t ≤ 1/8192) :
    (an_physicalLambda (L := aCube n) haar β hβ 1 /
      an_physicalLambda (L := aCube n) haar β hβ 0)^(aLength t).val ≤ (32/63 : ℝ) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_dyadic_box (aLength t).val (aLength n).val
    (aLength t).pos hlo
  let q := aDouble^[j] t
  have he : (aLength q).val = 2^j * (aLength t).val := aLength_iterate t j
  have hh := aCube_X_le_64 haar β hβ q n (by rw [he]; exact hj) (by rw [he]; exact hj')
  have env := aCube_envelope haar β hβ t hbase j
  let r := an_physicalLambda (L := aCube n) haar β hβ
  have hr0 : 0 < r 0 := an_physicalLambda_zero_pos haar β hβ
  have hn : 0 ≤ r 1 / r 0 := div_nonneg (an_physicalLambda_nonneg haar β hβ 1) hr0.le
  have heX : Real.exp (aX haar β hβ (aCube n) q) =
      an_normalizedTrace (L := aCube n) haar β hβ (aLength q).val := by
    letI : NeZero (q+2) := ⟨by omega⟩
    change Real.exp (Real.log (an_normalizedTrace (L := aCube n) haar β hβ (q+2))) =
      an_normalizedTrace (L := aCube n) haar β hβ (q+2)
    exact Real.exp_log (zero_lt_one.trans_le (an_normalizedTrace_one_le haar β hβ _ (by omega)))
  have heP : 2 ≤ (aLength q).val := by unfold aLength; dsimp; omega
  have hR : (r 1 / r 0)^(aLength q).val ≤ ((32/63 : ℝ)^(2^j)) := by
    calc
      _ ≤ Real.exp (aX haar β hβ (aCube n) q) - 1 := by
        rw [heX]
        exact aRatio_one_pow_le_excited haar β hβ _ _ heP
      _ ≤ Real.exp (64*aCubeX haar β hβ q) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr hh) _
      _ ≤ _ := env.trans (div_le_self (by positivity) (by norm_num))
  rw [he, Nat.mul_comm, pow_mul] at hR
  by_contra! hContra
  have hstrict : ((32/63 : ℝ)^(2^j)) < ((r 1/r 0)^(aLength t).val)^(2^j) :=
    pow_lt_pow_left₀ hContra (by norm_num) (by positivity)
  exact (not_lt_of_ge hR) hstrict

end

#print axioms aCube_firstRatio_pow
end YangMills.PurityGap

