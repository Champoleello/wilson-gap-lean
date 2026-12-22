import PurityGapWilsonHaarGramV3

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def halfWilson {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (A : Spatial L × Fin 3 → g.image) : ℝ := Real.exp (-β * sliceEnergy A / 2)

def degreeWilsonPrefactor {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ) (d : ℕ) : ℝ :=
  Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ)) * taylorWeight β g.n d

def WilsonTaylorFeature {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) (d : ℕ) (w : Fin d → SliceCoords g L)
    (A : Spatial L × Fin 3 → g.image) : ℝ :=
  Real.sqrt (degreeWilsonPrefactor (g := g) (L := L) β d) *
      halfWilson β A * avgTensorSlice haar d A w

def WilsonTaylorTrunc {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) (N : ℕ)
    (A B : Spatial L × Fin 3 → g.image) : ℝ :=
  ∫ H : Spatial L → g.image, halfWilson β A * halfWilson β B *
    Real.exp (-β * (Fintype.card (Spatial L × Fin 3) : ℝ)) *
    (∑ d ∈ Finset.range N, taylorWeight β g.n d * (sliceDot A (temporalTranslate H B))^d)
    ∂(Measure.pi fun _ => haar)

theorem WilsonTaylorTrunc_features {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) (A B : Spatial L × Fin 3 → g.image) :
    WilsonTaylorTrunc β haar N A B =
      ∑ d ∈ Finset.range N, ∑ w : Fin d → SliceCoords g L,
        WilsonTaylorFeature β haar d w A * WilsonTaylorFeature β haar d w B := by
  classical
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  unfold WilsonTaylorTrunc
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, Haar_slice_power_gram, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro w _
    have hk : 0 ≤ degreeWilsonPrefactor (g := g) (L := L) β d :=
      mul_nonneg (Real.exp_pos _).le (taylorWeight_nonneg hβ _ _)
    unfold WilsonTaylorFeature
    have hs := Real.sq_sqrt hk
    unfold degreeWilsonPrefactor at hs ⊢
    linear_combination
      -(halfWilson β A * halfWilson β B * avgTensorSlice haar d A w * avgTensorSlice haar d B w) * hs
  · intro d _
    have hcont : Continuous (fun H : Spatial L → g.image =>
        taylorWeight β g.n d * (sliceDot A (temporalTranslate H B))^d) := by
      simp_rw [sliceDot_power]
      apply Continuous.const_mul
      exact continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_temporal_tensor d B w)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem WilsonTaylorTrunc_shell {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) (A B : Spatial L × Fin 3 → g.image) :
    WilsonTaylorTrunc β haar (N+1) A B - WilsonTaylorTrunc β haar N A B =
      ∑ w : Fin N → SliceCoords g L, WilsonTaylorFeature β haar N w A *
        WilsonTaylorFeature β haar N w B := by
  rw [WilsonTaylorTrunc_features β hβ, WilsonTaylorTrunc_features β hβ,
    Finset.sum_range_succ]
  ring

end YangMills.PurityGap
#print axioms YangMills.PurityGap.WilsonTaylorTrunc_features
#print axioms YangMills.PurityGap.WilsonTaylorTrunc_shell

