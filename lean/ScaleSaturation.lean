import RateWilson

/-! A successful witness controls every sufficiently large integer period
on its entire fixed-coupling tail, including non-dyadic periods. -/
noncomputable section
namespace YangMills.PurityGap.Saturation
open MeasureTheory YangMills.PurityGap.Rate YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

def error (m : ℕ) := 2 * (1/124:ℝ)^(m+1)

theorem error_small {m : ℕ} (hm : 1 ≤ m) : error m ≤ 1/4097 := by
  unfold error
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/124) (by norm_num) (by omega : 2 ≤ m+1)) zero_le_two).trans
  norm_num

theorem error_lt {s : ℝ} (hs : 0 < s) : ∃ m : ℕ, 1 ≤ m ∧ error m < s := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < s/2 by positivity)
    (show (1:ℝ)/124 < 1 by norm_num)
  refine ⟨k+1,by omega,?_⟩
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/124) (by norm_num)
    (by omega : k ≤ k+1+1)
  unfold error
  linarith only [hk,hh]

section
variable (μ : Measure g.image) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (β : ℝ) (hβ : 0 ≤ β)

theorem whole_tail (t q m : ℕ) (hb : tail μ β hβ t ≤ 1/8191)
    (hm : 1 ≤ m) (h : 2*m*(t+2) ≤ q+2) :
    defect μ β hβ (aCube (aDouble q)) q ≤ error m := by
  let T := t+2
  let M := q+2
  have hT : 0 < T := by unfold T; omega
  have hM : T ≤ M := (Nat.le_mul_of_pos_left T (by omega : 0 < 2*m)).trans h
  obtain ⟨j,hlo,hhi⟩ := exists_nat_dyadic_box T (2*M) hT (by omega)
  let d := aDouble^[j] t
  have he : (aLength d).val = 2^j*T := aLength_iterate t j
  have he' : (aLength (aDouble q)).val = 2*M := aLength_double q
  have hp : m+1 ≤ 2^j := by
    by_contra! hh
    have hu := Nat.mul_le_mul_right T (by omega : 2^j ≤ m)
    change 2*m*T ≤ M at h
    rw [Nat.mul_assoc] at h
    omega
  have hdq : d ≤ q := by
    change d+2 = 2^j*T at he
    unfold M at hlo
    omega
  have hx := aCube_X_le_64 μ β hβ d (aDouble q) (by rw [he,he']; exact hlo)
    (by rw [he,he']; exact hhi)
  have he₁ := (envelope μ β hβ t hb le_rfl j).2
  have ht : 66*tail μ β hβ d ≤ (1/124:ℝ)^(m+1) :=
    he₁.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : 66*((1:ℝ)/8191) ≤ 1/124)
      _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp))
  have hl : aCubeX μ β hβ d ≤ tail μ β hβ d := by
    unfold tail
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  have hq := (aX_antitone μ β hβ (aCube (aDouble q)) hdq).trans hx
  unfold defect error
  linarith only [hq,hl,ht,tail_nonneg μ β hβ d,aX_nonneg μ β hβ (aCube (aDouble q)) (aDouble q)]
end

theorem propagate (W : WilsonFamily g) {k p P Q m : ℕ} (hβ : 0 ≤ W.beta k p)
    (hP : 3 ≤ P) (h : McircleAt W k p P) (hm : 1 ≤ m) (hl : 2*m*P ≤ Q) :
    SeedAt W k p Q (error m) := by
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  letI : W.haar.IsMulRightInvariant := publicHaar_rightInvariant g W.haar
  have hQ : 3 ≤ Q := hP.trans ((Nat.le_mul_of_pos_left P (by omega : 0 < 2*m)).trans hl)
  obtain ⟨t,rfl⟩ : ∃ t, P = t+2 := ⟨P-2, by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, Q = q+2 := ⟨Q-2, by omega⟩
  have hb : tail W.haar (W.beta k p) hβ t ≤ 1/8191 :=
    FiniteSeed.expTail (aCubeX_small_of_McircleAt W k p t hβ h)
  refine ⟨⟨by omega⟩,⟨by omega⟩,?_⟩
  rw [← defect_eq_log W.haar (W.beta k p) hβ q]
  exact whole_tail W.haar (W.beta k p) hβ t q m hb hm hl

theorem all_larger (W : WilsonFamily g) {k p P Q : ℕ} (hβ : 0 ≤ W.beta k p)
    (hP : 3 ≤ P) (h : McircleAt W k p P) (hl : 2*P ≤ Q) : McircleAt W k p Q := by
  obtain ⟨a,b,he⟩ := propagate W hβ hP h (m := 1) le_rfl (by simpa using hl)
  exact (seed_iff W _ _ _).mp ⟨a,b,he.trans (error_small le_rfl)⟩

#print axioms error_small
#print axioms whole_tail
#print axioms propagate
#print axioms all_larger
end YangMills.PurityGap.Saturation
