import MixingCriterion
import MixingResidual
import WindowFloor

/-! Scale-dependent versions of the opposite-slice comparison. These
are useful when the acceptable error tends to zero with the volume. -/
noncomputable section
namespace YangMills.PurityGap.Window
open Filter MeasureTheory YM YangMills.PurityGap.Mixing YangMills.PurityGap.Center
open YangMills.PurityGap.Exchange YangMills.PurityGap.Packet5.NativeMcircleBudget
open YangMills.PurityGap.Packet5.NativeBudgetInterface
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem log_cost_small {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have hh : 0 < 1-x := by linarith
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hh)).trans ?_
  rw [← one_div, sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

theorem scalar {a b d e s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hu : s ≤ 1)
    (ht : d ≤ s/8 → (1-s/8)^4 ≤ b/a^2)
    (hn : d^2+(b/a^2)^2 ≤ 1)
    (hl : (1-e)^2 ≤ b/a^2) (hr : b/a^2 ≤ 1-e) :
    let ψ := 2*Real.log a-Real.log b
    (d ≤ s/8 → ψ ≤ s) ∧ (e ≤ s/4 → ψ ≤ s) ∧ e ≤ ψ ∧ d^2 ≤ 2*ψ := by
  have lower : 1 - (2*Real.log a-Real.log b) ≤ b/a^2 := by
    have hh := Real.add_one_le_exp (Real.log (b/a^2))
    rw [Real.exp_log (by positivity),Real.log_div hb.ne' (by positivity),Real.log_pow] at hh
    norm_num at hh
    linarith
  refine ⟨?_,?_,by linarith only [lower,hr],by linarith only [hn,lower,sq_nonneg (b/a^2-1)]⟩
  · intro hd
    have hx : 0 < 1-s/8 := by linarith
    have he := Real.log_le_log (pow_pos hx 4) (ht hd)
    rw [Real.log_pow,Real.log_div hb.ne' (by positivity),Real.log_pow] at he
    norm_num at he
    linarith only [he,log_cost_small (by positivity : 0 ≤ s/8) (by linarith)]
  · intro he
    have hx : 0 < 1-s/4 := by linarith
    have h := Real.log_le_log (pow_pos hx 2)
      ((pow_le_pow_left₀ hx.le (sub_le_sub_left he 1) 2).trans hl)
    rw [Real.log_pow,Real.log_div hb.ne' (by positivity),Real.log_pow] at h
    norm_num at h
    linarith only [h,log_cost_small (by positivity : 0 ≤ s/4) (by linarith)]

variable (W : WilsonFamily g)
def loss (k p H : ℕ) [NeZero H] :=
  let L := 2*(2*H)
  letI : NeZero L := ⟨by unfold L; have := NeZero.ne H; omega⟩
  let ν := sliceMeasure W.haar L
  squareMass ν (residual ν (half ν (positiveKernel W.haar L (W.beta k p)) (H-1)))

theorem compare {k p : ℕ} (H : ℕ) [NeZero H] (hb : 0 ≤ W.beta k p) {s : ℝ}
    (hs : 0 ≤ s) (hu : s ≤ 1) :
    (atHalf W k p H ≤ s/8 → SeedAt W k p (2*H) s) ∧
    (loss W k p H ≤ s/4 → SeedAt W k p (2*H) s) ∧
    (SeedAt W k p (2*H) s → loss W k p H ≤ s ∧ (atHalf W k p H)^2 ≤ 2*s) := by
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne H)
  let L := 2*(2*(n+1))
  letI : NeZero L := ⟨by unfold L; omega⟩
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (Slice g.image L) := Pi.opensMeasurableSpace
  let ν := sliceMeasure W.haar L
  let β := W.beta k p
  let B := half ν (positiveKernel W.haar L β) n
  have ha := rectangularWilsonPartition_pos g L (2*(n+1)) β W.haar
  have hc := rectangularWilsonPartition_pos g L (2*(2*(n+1))) β W.haar
  have hw : Wave ν B := half_wave ν (wilson_cont W.haar L β)
    ((wilsonBarrier W.haar L).positive β hb) (wilson_symm W.haar β) n
    (by unfold ν; rw [loop_eq W.haar L (2*(n+1)) β hb]; exact ha)
  have he := ratio (sliceMeasure W.haar L) (wilson_cont W.haar L β) (wilson_symm W.haar β) n
  rw [loop_eq W.haar L (2*(2*(n+1))) β hb,loop_eq W.haar L (2*(n+1)) β hb] at he
  have hm := scalar (d := mixing ν B) (e := squareMass ν (residual ν B)) ha hc hs hu
    (by rw [← he]; exact sufficient ν hw (marg ν hw) (by linarith : s/8 ≤ 1))
    (by rw [← he]; exact necessary ν hw)
    (by rw [← he]; exact (sandwich ν hw).2.1)
    (by rw [← he]; exact (sandwich ν hw).2.2)
  exact ⟨fun h => ⟨inferInstance,inferInstance,hm.1 h⟩,
    fun h => ⟨inferInstance,inferInstance,hm.2.1 h⟩,fun ⟨_,_,h⟩ =>
      ⟨hm.2.2.1.trans h,hm.2.2.2.trans (mul_le_mul_of_nonneg_left h (by norm_num))⟩⟩

#print axioms log_cost_small
#print axioms scalar
#print axioms compare
end YangMills.PurityGap.Window

