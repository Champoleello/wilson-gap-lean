import MixingLoop
import CenterBox
import ExchangeThreshold

/-! A total-variation test on opposite slices of the short Wilson torus.
The threshold concerns the joint law of both entire slices. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem log_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (1-1/73:ℝ)^4 ≤ b/a^2) :
    2 * Real.log a - Real.log b ≤ 1/18 := by
  have he : (1-1/73:ℝ)^4 = ((73:ℝ)/72)⁻¹ ^ 4 := by norm_num
  have hp := Real.log_le_log (by norm_num : (0:ℝ) < (1-1/73)^4) h
  rw [he, Real.log_pow, Real.log_inv, Real.log_div hb.ne' (pow_ne_zero _ ha.ne'),
    Real.log_pow] at hp
  norm_num at hp
  linarith only [hp, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 73/72)]

theorem log_upper {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * Real.log a - Real.log b ≤ 1/12000) (he : d^2 + (b/a^2)^2 ≤ 1) :
    d ≤ 1/73 := by
  have hp : 1-1/12000 ≤ b/a^2 := by
    have hu := Real.add_one_le_exp (Real.log (b/a^2))
    rw [Real.exp_log (by positivity), Real.log_div hb.ne' (by positivity), Real.log_pow] at hu
    norm_num at hu
    linarith only [hu,h]
  nlinarith only [he,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/12000) hp 2]

variable (μ : Measure g.image)

def distance (L H : ℕ) [NeZero L] (β : ℝ) :=
  mixing (sliceMeasure μ L) (half (sliceMeasure μ L) (positiveKernel μ L β) (H-1))

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem finite_test (L H : ℕ) [NeZero L] [NeZero H] (β : ℝ) (hb : 0 ≤ β) :
    let ψ := 2 * Real.log (rectangularWilsonPartition g L (2*H) β μ) -
      Real.log (rectangularWilsonPartition g L (2*(2*H)) β μ)
    (distance μ L H β ≤ 1/73 → ψ ≤ 1/18) ∧ (ψ ≤ 1/12000 → distance μ L H β ≤ 1/73) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne H)
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (Slice g.image L) := Pi.opensMeasurableSpace
  let ν := sliceMeasure μ L
  let B := half ν (positiveKernel μ L β) n
  have ha := rectangularWilsonPartition_pos g L (2*(n+1)) β μ
  have hc := rectangularWilsonPartition_pos g L (2*(2*(n+1))) β μ
  have hw : Wave ν B := half_wave ν (wilson_cont μ L β)
    ((wilsonBarrier μ L).positive β hb) (wilson_symm μ β) n
    (by unfold ν; rw [loop_eq μ L (2*(n+1)) β hb]; exact ha)
  have he := ratio (sliceMeasure μ L) (wilson_cont μ L β) (wilson_symm μ β) n
  rw [loop_eq μ L (2*(2*(n+1))) β hb,loop_eq μ L (2*(n+1)) β hb] at he
  constructor
  · intro ht
    apply log_lower ha hc
    rw [← he]
    exact sufficient ν hw (marg ν hw) (by norm_num : (1:ℝ)/73 ≤ 1) ht
  · intro ht
    apply log_upper ha hc ht
    rw [← he]
    exact necessary ν hw

variable (W : WilsonFamily g)
def atHalf (k p H : ℕ) [NeZero H] :=
  distance W.haar (2*(2*H)) H (W.beta k p)

theorem at_half (k p H : ℕ) [NeZero H] (hb : 0 ≤ W.beta k p) :
    (atHalf W k p H ≤ 1/73 → SeedAt W k p (2*H) (1/18)) ∧
    (SeedAt W k p (2*H) (1/12000) → atHalf W k p H ≤ 1/73) := by
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  have ht := finite_test W.haar (2*(2*H)) H (W.beta k p) hb
  exact ⟨fun h => ⟨inferInstance,inferInstance,ht.1 h⟩,fun ⟨_,_,h⟩ => ht.2 h⟩

#print axioms log_lower
#print axioms log_upper
#print axioms finite_test
#print axioms at_half
end YangMills.PurityGap.Mixing
