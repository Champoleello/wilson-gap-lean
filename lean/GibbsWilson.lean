import GibbsCanonical
import PurityGapWilsonNormalizeV2
import PurityGapWilsonUniformV4

/-! No change of action, representation, or boundary conditions. U is the
mean of the full shifted Wilson energy, not its value on one sample. -/
noncomputable section
namespace YangMills.PurityGap.Gibbs
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem continuous_energy (g : GaugeGroup) (L M : ℕ) [NeZero L] [NeZero M] :
    Continuous (rectangularWilsonEnergy (g := g) (L := L) (M := M)) := by
  unfold rectangularWilsonEnergy
  apply continuous_finsetSum _
  intro p _
  change Continuous (fun U : RectLinks g.image L M =>
    pubDefect g (rectPlaquette U p.1 p.2.val.1 p.2.val.2))
  apply (continuous_pubDefect g).comp
  unfold rectPlaquette
  fun_prop

theorem defect_le_two (g : GaugeGroup) (p : g.image) : pubDefect g p ≤ 2 := by
  have ht : -((g.n+1 : ℕ) : ℝ) ≤ p.val.val.trace.re := by
    unfold Matrix.trace
    rw [Complex.re_sum]
    calc
      _ = ∑ _ : Fin (g.n+1), (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact (neg_le_neg (entry_norm_bound_of_unitary p.val.property i i)).trans
          ((neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))
  unfold pubDefect
  have hh : -1 ≤ p.val.val.trace.re / ((g.n+1 : ℕ) : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [neg_one_mul] using ht)
  linarith

theorem energy_limits {L M : ℕ} [NeZero L] [NeZero M] (a : RectLinks g.image L M) :
    0 ≤ rectangularWilsonEnergy (g := g) a ∧
    rectangularWilsonEnergy (g := g) a ≤ 12*(L:ℝ)^3*M := by
  let d (p : RectSite L M × Directions) :=
    pubDefect g (rectPlaquette a p.1 p.2.val.1 p.2.val.2)
  change 0 ≤ ∑ p, d p ∧ ∑ p, d p ≤ _
  refine ⟨Finset.sum_nonneg fun p _ => pubDefect_nonneg g _, ?_⟩
  have hc : Fintype.card Directions = 6 := by decide
  calc
    _ ≤ ∑ _ : RectSite L M × Directions, (2:ℝ) :=
      Finset.sum_le_sum fun p _ => defect_le_two g _
    _ = _ := by
      simp [RectSite,Spatial,ZMod.card,hc]
      ring

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

def meanEnergy (L M : ℕ) [NeZero L] [NeZero M] : ℝ → ℝ :=
  energy (Measure.pi (fun _ : RectSite L M × Fin 4 => μ))
    (rectangularWilsonEnergy (g := g) (L := L) (M := M))

theorem wilsonLaw (L M : ℕ) [NeZero L] [NeZero M] :
    Law (fun b => Real.log (rectangularWilsonPartition g L M b μ)) (meanEnergy μ L M) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (RectSite L M × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (RectLinks g.image L M) := Pi.opensMeasurableSpace
  exact canonical (Measure.pi (fun _ : RectSite L M × Fin 4 => μ)) _ (continuous_energy g L M)

theorem meanEnergy_limits (L M : ℕ) [NeZero L] [NeZero M] (b : ℝ) :
    0 ≤ meanEnergy μ L M b ∧ meanEnergy μ L M b ≤ 12*(L:ℝ)^3*M := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (RectSite L M × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (RectLinks g.image L M) := Pi.opensMeasurableSpace
  exact energy_range (Measure.pi (fun _ : RectSite L M × Fin 4 => μ)) _
    (continuous_energy g L M) (energy_limits (g := g)) b

variable (P : ℕ) [NeZero P] [NeZero (2*P)]

def psi (β : ℝ) : ℝ := 2 * Real.log (rectangularWilsonPartition g (2*P) P β μ) -
    Real.log (rectangularWilsonPartition g (2*P) (2*P) β μ)

def hi : ℝ → ℕ → ℝ := upper (meanEnergy μ (2*P) P) (meanEnergy μ (2*P) (2*P))
def lo : ℝ → ℕ → ℝ := lower (meanEnergy μ (2*P) P) (meanEnergy μ (2*P) (2*P))

theorem wilson_bracket (β : ℝ) {n : ℕ} (hn : 0 < n) :
    lo μ P β n ≤ psi μ P β ∧ psi μ P β ≤ hi μ P β n :=
  bracket (wilsonLaw μ (2*P) P) (wilsonLaw μ (2*P) (2*P)) β n hn

theorem wilson_strict (β s : ℝ) :
    psi μ P β < s ↔ ∃ n : ℕ, 0 < n ∧ hi μ P β n < s :=
  upper_iff (wilsonLaw μ (2*P) P) (wilsonLaw μ (2*P) (2*P)) β s

/-- Sufficient uniform-grid accuracy. The fourth power explicitly warns
against treating fixed-resolution data as a continuum certificate. -/
theorem wilson_width {β : ℝ} (hb : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    hi μ P β n - lo μ P β n ≤ β * (384 * (P:ℝ)^4) / n := by
  unfold hi lo
  rw [width]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hb
  unfold totalDrop
  have h₁ := (meanEnergy_limits μ (2*P) P 0).2
  have h₂ := (meanEnergy_limits μ (2*P) (2*P) 0).2
  push_cast at h₁ h₂
  linarith only [h₁,h₂,(meanEnergy_limits μ (2*P) P β).1,
    (meanEnergy_limits μ (2*P) (2*P) β).1]

/-- An elementary finite-volume region with positive coupling. It shrinks
as P grows and cannot certify the fine end of a tuned trajectory. -/
theorem finite_region {β : ℝ} (hb : 0 ≤ β) :
    psi μ P β ≤ β * (192*(P:ℝ)^4) := by
  have H := wilsonLaw μ (2*P) P
  have K := wilsonLaw μ (2*P) (2*P)
  have f := H.tangent β 0
  have k := K.tangent 0 β
  rw [H.start] at f
  rw [K.start] at k
  have e := (meanEnergy_limits μ (2*P) (2*P) 0).2
  push_cast at e
  unfold psi
  linarith only [f,k,mul_nonneg hb (meanEnergy_limits μ (2*P) P β).1,
    mul_le_mul_of_nonneg_left e hb]

theorem positive_example :
    psi μ 4 (1/268435456) ≤ 1/4097 := by
  apply (finite_region μ 4 (by norm_num : (0:ℝ) ≤ 1/268435456)).trans
  norm_num

#print axioms finite_region
#print axioms positive_example
#print axioms energy_limits
#print axioms wilsonLaw
#print axioms meanEnergy_limits
#print axioms wilson_bracket
#print axioms wilson_strict
#print axioms wilson_width
end YangMills.PurityGap.Gibbs
