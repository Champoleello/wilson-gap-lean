import RateEndpoint

/-! A moving period. The physical time T may now depend on both indices.
The comparison is strictly finite and uses the same bare coupling. -/
noncomputable section
namespace YangMills.PurityGap.Window
open MeasureTheory Filter YM YM.Extraction YM.EveryPhase
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Packet5.NativeBudgetInterface YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

def tol (M T : ℝ) : ℝ := Real.exp (-(M*T)) / 16384

theorem tol_pos (M T : ℝ) : 0 < tol M T := by unfold tol; positivity

theorem tol_small {M T : ℝ} (hm : 0 < M) (ht : 0 < T) :
    tol M T ≤ 1/16384 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hm.le ht.le))) (by norm_num)

theorem tail_le {x s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/2) (hx : x ≤ s) :
    Real.exp x - 1 ≤ 2*s := by
  have hh := (Real.exp_le_exp.mpr hx).trans
    (Real.exp_bound_div_one_sub_of_interval hs (by linarith))
  have he : 1/(1-s) ≤ 2*s+1 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-s)]
    nlinarith
  linarith

theorem start (W : WilsonFamily g) {k p : ℕ} {M T : ℝ} (hb : 0 ≤ W.beta k p)
    (hm : 0 < M) (ht : 0 < T) (h : SeedRow W (tol M T) T k p) :
    Rate.Initial W (2*tol M T) T k p := by
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  letI : W.haar.IsMulRightInvariant := publicHaar_rightInvariant g W.haar
  obtain ⟨P,hP,hcut,hs⟩ := h
  obtain ⟨t,rfl⟩ : ∃ t, P = t+2 := ⟨P-2, by omega⟩
  obtain ⟨_,_,hh⟩ := hs
  have h₀ : defect W.haar (W.beta k p) hb (aCube (aDouble t)) t ≤ tol M T := by
    rw [defect_eq_log]; exact hh
  have hx := aX_antitone W.haar (W.beta k p) hb (aCube (aDouble t))
    (show t ≤ aDouble t by unfold aDouble; omega)
  unfold defect at h₀
  refine ⟨t,hb,hcut,?_⟩
  change Real.exp (aCubeX W.haar (W.beta k p) hb t) - 1 ≤ _
  apply tail_le (tol_pos M T).le ((tol_small hm ht).trans (by norm_num))
  unfold aCubeX
  linarith only [hx,h₀]

theorem absorb (M T : ℝ) (a : ℕ) (ha : 1 ≤ a) :
    (66 * (2 * tol M T))^a ≤ (1/Real.exp (M*T))^a/64 := by
  have h : 66*(2*tol M T) ≤ (1/Real.exp (M*T))*(1/64) := by
    unfold tol
    rw [Real.exp_neg,one_div]
    linarith only [inv_pos.mpr (Real.exp_pos (M*T))]
  have hh := pow_le_pow_left₀ (by have := tol_pos M T; positivity) h a
  refine hh.trans ?_
  have h64 : (1/64:ℝ)^a ≤ 1/64 := by
    simpa only [pow_one] using (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) ha)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h64
    (by positivity : 0 ≤ (1/Real.exp (M*T))^a)).trans_eq (by ring)

variable (C : Family g.core)

theorem transfer (H : C.Makes) {k p : ℕ} {M T : ℝ} (hm : 0 < M) (ht : 0 < T)
    (hv : 8*T ≤ volumePeriod C p)
    (h : SeedRow (wilsonFamily C) (tol M T) T k p) :
    ThermalRow C H M k p := by
  have hK : 1 < Real.exp (M*T) := Real.one_lt_exp_iff.mpr (mul_pos hm ht)
  have hh := Rate.native C H (B := 1) hK ht
    (by linarith only [tol_small hm ht] : 2*tol M T ≤ 1/8191)
    (absorb M T) (by norm_num; exact hv)
    (start _ (beta_nonneg C H _ _) hm ht h)
  rwa [Real.log_exp,mul_div_cancel_right₀ _ ht.ne'] at hh

def Hit (M : ℝ) (k p : ℕ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ 8*T ≤ volumePeriod C p ∧
    SeedRow (wilsonFamily C) (tol M T) T k p

theorem gaps {f : Order} {S : Table C.book} (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {M : ℝ} (hm : 0 < M) (h : Often u (Hit C M)) :
    Gap C L M :=
  gap_of_trace C F L _ O hm (h.mono fun _ hh => hh.mono fun _ ⟨_,ht,hv,hs⟩ =>
    transfer C F.room.cutoff hm ht hv hs)

#print axioms start
#print axioms absorb
#print axioms transfer
#print axioms gaps
end YangMills.PurityGap.Window

