import PurityGapWilsonTruncatedV2

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

abbrev WilsonSlice (g : GaugeGroup) (L : ℕ) := Spatial L × Fin 3 → g.image

def wilsonSpatialHaar {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) : Measure (WilsonSlice g L) :=
  Measure.pi fun _ => haar

theorem tensorSlice_norm_le_one {g : GaugeGroup} {L : ℕ} (d : ℕ)
    (A : WilsonSlice g L) (w : Fin d → SliceCoords g L) :
    ‖tensorSlice d A w‖ ≤ 1 := by
  unfold tensorSlice
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by
    rw [Real.norm_eq_abs]
    exact gaugeCoord_abs_le_one _ _ _

theorem continuous_spatial_tensor {g : GaugeGroup} {L : ℕ} (d : ℕ)
    (H : Spatial L → g.image) (w : Fin d → SliceCoords g L) :
    Continuous (fun A : WilsonSlice g L => tensorSlice d (temporalTranslate H A) w) := by
  unfold tensorSlice
  apply continuous_finsetProd _
  intro i _
  apply (continuous_gaugeCoord g ((w i).2)).comp
  unfold temporalTranslate
  fun_prop

theorem continuous_avgTensorSlice {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → SliceCoords g L) :
    Continuous (fun A : WilsonSlice g L => avgTensorSlice haar d A w) := by
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  unfold avgTensorSlice
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro A
    exact (continuous_temporal_tensor d A w).aestronglyMeasurable
  · intro A
    exact Filter.Eventually.of_forall fun H => tensorSlice_norm_le_one d (temporalTranslate H A) w
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun H => continuous_spatial_tensor d H w

theorem continuous_WilsonTaylorFeature {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → SliceCoords g L) :
    Continuous (WilsonTaylorFeature (g := g) (L := L) β haar d w) := by
  have hh : Continuous (halfWilson (g := g) (L := L) β) := by
    unfold halfWilson
    exact Real.continuous_exp.comp (((continuous_sliceEnergy g L).const_mul (-β)).div_const 2)
  exact (continuous_const.mul hh).mul (continuous_avgTensorSlice haar d w)

theorem memLp_WilsonTaylorFeature {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (d : ℕ)
    (w : Fin d → SliceCoords g L) :
    MemLp (WilsonTaylorFeature (g := g) (L := L) β haar d w) 2 (wilsonSpatialHaar haar) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure (wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  exact (continuous_WilsonTaylorFeature β haar d w).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.continuous_avgTensorSlice
#print axioms YangMills.PurityGap.continuous_WilsonTaylorFeature
#print axioms YangMills.PurityGap.memLp_WilsonTaylorFeature
