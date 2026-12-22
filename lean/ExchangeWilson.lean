import ExchangeCertificates
import PurityGapWilsonActualCubeGap

/-! A finite criterion for the actual Wilson transfer. The spatial enlargement
is estimated through its purity defect before converting back to a ground weight. -/
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {g : GaugeGroup}

section
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

/-- Time T corresponds to the index t = T - 2. -/
def defect (L : Fin 3 → ℕ+) (t : ℕ) : ℝ :=
  2 * aX μ β hβ L t - aX μ β hβ L (aDouble t)

def weight (L : Fin 3 → ℕ+) (t : ℕ) : ℝ := Real.exp (-aX μ β hβ L t)

theorem weight_le_of_defect (L : Fin 3 → ℕ+) (t : ℕ) {b : ℝ}
    (hb : 1/2 < b) (h : Q b ≤ Real.exp (-defect μ β hβ L t)) :
    b ≤ weight μ β hβ L t :=
  groundWeight (aX_antitone μ β hβ L (show t ≤ aDouble t by unfold aDouble; omega))
    (aX_doubling μ β hβ L t) hb h

/-- Stretch one spatial direction from 2T to 4T. The same other lengths,
coupling and Haar measure occur throughout. -/
theorem directional_defect (L : Fin 3 → ℕ+) (i : Fin 3) (t : ℕ) :
    defect μ β hβ (aStretch L i (aDouble (aDouble t))) t ≤
      4 * aX μ β hβ (aStretch L i (aDouble t)) t := by
  have e₁ := aStretch_exchange μ β hβ L i t (aDouble t)
  have e₂ := aStretch_exchange μ β hβ L i t (aDouble (aDouble t))
  have e₃ := aStretch_exchange μ β hβ L i (aDouble t) (aDouble (aDouble t))
  simp only [aLengthR_double] at e₁ e₂ e₃
  exact cancel e₁ e₂ e₃ (aX_nonneg μ β hβ _ _)
    (aX_antitone μ β hβ _ (by unfold aDouble; omega)) (aX_nonneg μ β hβ _ _)

theorem directional_weight (L : Fin 3 → ℕ+) (i : Fin 3) (t : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (h : u ≤ weight μ β hβ (aStretch L i (aDouble t)) t)
    (hv : 1/2 < v) (hq : Q v ≤ u^4) :
    v ≤ weight μ β hβ (aStretch L i (aDouble (aDouble t))) t :=
  growWeight (directional_defect μ β hβ L i t)
    (aX_antitone μ β hβ _ (by unfold aDouble; omega))
    (aX_doubling μ β hβ _ _) hu h hv hq

/-- The three spatial enlargements leave the time length fixed. The temporal
doubling is performed only after the third enlargement. -/
theorem cube_step (t : ℕ) {u a b c r : ℝ}
    (hu : 1/2 < u) (h : u ≤ weight μ β hβ (aCube (aDouble t)) t)
    (hs : 1/2 < a ∧ Q a ≤ u^4 ∧ 1/2 < b ∧ Q b ≤ a^4 ∧
        1/2 < c ∧ Q c ≤ b^4 ∧ 1/2 < r ∧ r * Q c ≤ c^2) :
    r ≤ weight μ β hβ (aCube (aDouble (aDouble t))) (aDouble t) := by
  obtain ⟨ha,hqa,hb,hqb,hc,hqc,hr,hqr⟩ := hs
  let d := aDouble t
  let e := aDouble d
  let L₀ := aCube d
  let L₁ : Fin 3 → ℕ+ := ![aLength e, aLength d, aLength d]
  let L₂ : Fin 3 → ℕ+ := ![aLength e, aLength e, aLength d]
  let L₃ := aCube e
  have e00 : aStretch L₀ 0 d = L₀ := by
    funext j; fin_cases j <;> simp [aStretch,L₀,aCube,Function.update]
  have e01 : aStretch L₀ 0 e = L₁ := by
    funext j; fin_cases j <;> simp [aStretch,L₀,L₁,aCube,Function.update]
  have e11 : aStretch L₁ 1 d = L₁ := by
    funext j; fin_cases j <;> simp [aStretch,L₁,Function.update]
  have e12 : aStretch L₁ 1 e = L₂ := by
    funext j; fin_cases j <;> simp [aStretch,L₁,L₂,Function.update]
  have e22 : aStretch L₂ 2 d = L₂ := by
    funext j; fin_cases j <;> simp [aStretch,L₂,Function.update]
  have e23 : aStretch L₂ 2 e = L₃ := by
    funext j; fin_cases j <;> simp [aStretch,L₂,L₃,aCube,Function.update]
  have h₁ : a ≤ weight μ β hβ L₁ t := by
    rw [← e01]
    apply directional_weight μ β hβ L₀ 0 t (by linarith : 0 ≤ u) _ ha hqa
    rw [e00]; exact h
  have h₂ : b ≤ weight μ β hβ L₂ t := by
    rw [← e12]
    apply directional_weight μ β hβ L₁ 1 t (by linarith : 0 ≤ a) _ hb hqb
    rw [e11]; exact h₁
  have h₃ : c ≤ weight μ β hβ L₃ t := by
    rw [← e23]
    apply directional_weight μ β hβ L₂ 2 t (by linarith : 0 ≤ b) _ hc hqc
    rw [e22]; exact h₂
  exact doubleWeight (aX_doubling μ β hβ L₃ t) (by linarith : 0 < c) h₃
    (aX_nonneg μ β hβ L₃ t) (by linarith) hqr

theorem chain_weight (t : ℕ) {s b : ℝ} {n : ℕ}
    (seed : defect μ β hβ (aCube (aDouble t)) t ≤ s)
    (ch : Chain s n b) :
    b ≤ weight μ β hβ (aCube (aDouble (aDouble^[n] t))) (aDouble^[n] t) := by
  induction ch with
  | start hb h =>
    apply weight_le_of_defect μ β hβ (aCube (aDouble t)) t hb
    have he := Real.add_one_le_exp (-defect μ β hβ (aCube (aDouble t)) t)
    exact h.trans (by linarith only [seed, he])
  | @step n u r a b c prev hs ih =>
    rw [Function.iterate_succ_apply']
    exact cube_step μ β hβ _ prev.half ih hs

theorem recovered (t : ℕ) {s : ℝ} {n : ℕ}
    (seed : defect μ β hβ (aCube (aDouble t)) t ≤ s) (cert : Certificate s n) :
    defect μ β hβ (aCube (aDouble (aDouble^[n] t))) (aDouble^[n] t) ≤ 1/4097 := by
  obtain ⟨b,ch,hb⟩ := cert
  have h := chain_weight μ β hβ t seed ch
  let m := aDouble^[n] t
  let L := aCube (aDouble m)
  have hs : (4097:ℝ)/4098 ≤ (Real.exp (-aX μ β hβ L m))^2 :=
    hb.trans (pow_le_pow_left₀ (by linarith [ch.half]) h 2)
  have he : Real.exp (-(1/4097 : ℝ)) ≤ 4097/4098 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (1/4097 : ℝ)]
  rw [pow_two, ← Real.exp_add] at hs
  have hh := Real.exp_le_exp.mp (he.trans hs)
  change 2 * aX μ β hβ L m - aX μ β hβ L (aDouble m) ≤ _
  linarith only [hh, aX_nonneg μ β hβ L (aDouble m)]

theorem defect_eq_log (t : ℕ) :
    letI : NeZero (t+2) := ⟨by omega⟩
    letI : NeZero (2*(t+2)) := ⟨by omega⟩
    defect μ β hβ (aCube (aDouble t)) t =
      2 * Real.log (rectangularWilsonPartition g (2*(t+2)) (t+2) β μ) -
        Real.log (rectangularWilsonPartition g (2*(t+2)) (2*(t+2)) β μ) := by
  let L := aCube (aDouble t)
  letI : NeZero (t+2) := ⟨by omega⟩
  letI : NeZero (aDouble t+2) := ⟨by unfold aDouble; omega⟩
  letI : NeZero (2*(t+2)) := ⟨by omega⟩
  have e (u v n m : ℕ) [NeZero u] [NeZero v] [NeZero n] [NeZero m] (h : u=v) (k : n=m) :
      rectangularWilsonPartition g u n β μ = rectangularWilsonPartition g v m β μ := by
    subst v; subst m; rfl
  have split (p : ℕ) :
      Real.log (rectangularWilsonPartition g (aLength (aDouble t)).val (aLength p).val β μ) =
        aLengthR p * aGroundLog μ β hβ L + aX μ β hβ L p := by
    rw [← aCubePartition_eq_public]
    exact an_logPartition_split (L := L) μ β hβ (aLength p).val (by unfold aLength; dsimp; omega)
  have he : (aLength (aDouble t)).val = 2*(t+2) := aLength_double t
  rw [← e _ _ _ _ he (show (aLength t).val = t+2 from rfl),
    ← e _ _ _ _ he he, split, split, aLengthR_double]
  change 2 * aX μ β hβ L t - aX μ β hβ L (aDouble t) = _
  ring

end
#print axioms directional_defect
#print axioms cube_step
#print axioms chain_weight
#print axioms recovered
#print axioms defect_eq_log
end YangMills.PurityGap.Exchange
