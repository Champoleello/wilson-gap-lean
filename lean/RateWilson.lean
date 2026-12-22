import ExchangeThreshold
import RateTransfer
import FiniteSeedGap

/-! Conversion from a finite witness to a bound at the actual period of
the family. The factor determined by B restricts the volume only. -/
noncomputable section
namespace YangMills.PurityGap.Rate
open MeasureTheory YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : WilsonFamily g)

def actualTail (k p t : ℕ) (hβ : 0 ≤ C.beta k p) : ℝ :=
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  tail C.haar (C.beta k p) hβ t

def Initial (y T : ℝ) (k p : ℕ) : Prop :=
  ∃ (t : ℕ) (hβ : 0 ≤ C.beta k p),
    ((aLength t).val:ℝ) ≤ ((C.denominator k).val:ℝ)*T ∧ actualTail C k p t hβ ≤ y

theorem initial_of_seed {k p : ℕ} {T : ℝ} (hb : 0 ≤ C.beta k p)
    (h : SeedRow C (1/4097) T k p) : Initial C (1/8191) T k p := by
  obtain ⟨P,hP,hcut,hs⟩ := h
  let t := P - 2
  have he : t+2 = P := by dsimp [t]; omega
  have hm : McircleAt C k p (t+2) := by rw [he]; exact (seed_iff C k p P).mp hs
  refine ⟨t,hb,?_,FiniteSeed.expTail (aCubeX_small_of_McircleAt C k p t hb hm)⟩
  change ((t+2:ℕ):ℝ) ≤ _
  rw [he]; exact hcut

theorem initial_of_chain {k p : ℕ} {s y T b : ℝ} {n : ℕ} (hβ : 0 ≤ C.beta k p)
    (hy : 0 ≤ y) (ch : Chain s n b) (hw : w y ≤ b)
    (h : SeedRow C s T k p) : Initial C y (2^n*T) k p := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  obtain ⟨P,hP,hcut,hs⟩ := h
  let t := P - 2
  have he : t+2 = P := by dsimp [t]; omega
  have hm : SeedAt C k p (t+2) s := by rw [he]; exact hs
  obtain ⟨_,_,hh⟩ := hm
  have h₀ : defect C.haar (C.beta k p) hβ (aCube (aDouble t)) t ≤ s := by
    rw [defect_eq_log]; exact hh
  have hq := hw.trans (chain_weight C.haar (C.beta k p) hβ t h₀ ch)
  refine ⟨aDouble^[n] t,hβ,?_,(weight_iff hy).mp hq⟩
  rw [aLength_iterate, show (aLength t).val = P from he]
  push_cast
  calc
    _ ≤ (2:ℝ)^n * (((C.denominator k).val:ℝ)*T) :=
      mul_le_mul_of_nonneg_left hcut (by positivity)
    _ = _ := by ring

theorem initial44 {k p : ℕ} {T : ℝ} (hβ : 0 ≤ C.beta k p)
    (h : SeedRow C (1/44) T k p) : Initial C (1/78000) (256*T) k p := by
  simpa only [show (2:ℝ)^8 = 256 by norm_num] using
    initial_of_chain C hβ (by norm_num : (0:ℝ) ≤ 1/78000) chain44 (by norm_num [w]) h

theorem actual_decay (k p t n : ℕ) (hβ : 0 ≤ C.beta k p)
    {y K T : ℝ} {B : ℕ} (hK : 1 < K) (hT : 0 < T)
    (hu : y ≤ 1/8191) (hbase : actualTail C k p t hβ ≤ y)
    (habs : ∀ a : ℕ, B ≤ a → (66*y)^a ≤ (1/K)^a/64)
    (hlo : (4*(B+1))*(aLength t).val ≤ (aLength n).val)
    (hside : (aLength n).val = (C.period p * C.denominator k).val)
    (hcut : ((aLength t).val : ℝ) ≤ ((C.denominator k).val : ℝ)*T) :
    letI : IsProbabilityMeasure C.haar := C.probability
    letI : C.haar.IsHaarMeasure := C.invariantHaar
    letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
    let M := (aLength n).val
    letI : NeZero M := ⟨(aLength n).ne_zero⟩
    rectangularWilsonPartition g M M (C.beta k p) C.haar /
      (an_physicalLambda (L := aCube n) C.haar (C.beta k p) hβ 0)^M - 1 ≤
       Real.exp (-(Real.log K / T) * ((C.period p).val:ℝ)) / 4096 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  let M := (aLength n).val
  let D := (C.denominator k).val
  let V := (C.period p).val
  let P := (aLength t).val
  letI : NeZero M := ⟨(aLength n).ne_zero⟩
  have hh := late_decay C.haar (C.beta k p) hβ t n hK hbase hu habs hlo
  change rectangularWilsonPartition g M M (C.beta k p) C.haar / _ - 1 ≤ _
  rw [← aCubePartition_eq_public g n M]
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hD : 0 < (D:ℝ) := by exact_mod_cast (C.denominator k).pos
  have hV : 0 ≤ (V:ℝ) := by positivity
  have hP : 0 < (P:ℝ) := by exact_mod_cast (aLength t).pos
  have hblocks : M = V*D := hside
  have hh' := div_le_div_of_nonneg_left (Real.log_nonneg hK.le) hP hcut
  change -(Real.log K) / (P:ℝ) * (M:ℝ) ≤ -(Real.log K/T) * (V:ℝ)
  rw [hblocks, Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_right hh' (mul_nonneg hV hD.le)
  change Real.log K / ((D:ℝ) * T) * ((V:ℝ)*(D:ℝ)) ≤ _ at hmul
  have heq : Real.log K / ((D:ℝ)*T) * ((V:ℝ)*(D:ℝ)) =
      (Real.log K / T) * (V:ℝ) := by field_simp
  rw [heq] at hmul
  simpa only [neg_div, neg_mul] using neg_le_neg hmul

#print axioms initial_of_seed
#print axioms initial_of_chain
#print axioms initial44
#print axioms actual_decay
end YangMills.PurityGap.Rate
