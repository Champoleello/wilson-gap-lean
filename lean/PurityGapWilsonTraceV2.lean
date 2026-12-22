import PurityGapWilsonSpectralV3
import PurityGapWilsonCycleReindexV2
import PurityGapWilsonCycleLimitV2
import GramGeneralTrace
import SpectralMultiplicityCount

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace YangMills.PurityGap

abbrev WilsonFinFeatures (g : GaugeGroup) (L N : ℕ) [NeZero L] :=
  {i : WilsonFeatureIndex g L // i ∈ wilsonFeatureSet g L N}

theorem wilsonCycleTrunc_selected {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (N : ℕ) (hM : 2 ≤ M) :
    ENNReal.ofReal (∫ x : ZMod M → WilsonSlice g L, (∏ i, WilsonTaylorTrunc β haar N (x i) (x (i+1)))
      ∂Measure.pi (fun _ => wilsonSpatialHaar haar)) =
      ∑' k, (ENNReal.ofReal ((wilsonTruncData (L := L) β haar N).value k))^M := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  letI : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let φ : WilsonFinFeatures g L N → WilsonSlice g L → ℝ :=
    fun i => WilsonTaylorFeature β haar i.val.1 i.val.2
  have hp (i : WilsonFinFeatures g L N) : MemLp (φ i) 2 μ :=
    memLp_WilsonTaylorFeature β haar i.val.1 i.val.2
  have hi (i j : WilsonFinFeatures g L N) : Integrable (fun z => φ i z * φ j z) μ :=
    (hp i).integrable_mul (hp j)
  have he (A B : WilsonSlice g L) :
      WilsonTaylorTrunc β haar N A B = ∑ i : WilsonFinFeatures g L N, φ i A * φ i B := by
    rw [WilsonTaylorTrunc_features β hβ]
    have hh := Finset.sum_attach (s := wilsonFeatureSet g L N)
      (f := fun i => WilsonTaylorFeature β haar i.1 i.2 A * WilsonTaylorFeature β haar i.1 i.2 B)
    unfold wilsonFeatureSet at hh
    rw [Finset.sum_sigma] at hh
    exact hh.symm
  have hT : wilsonTruncOp (L := L) β haar N =
      featureOperator μ Finset.univ (fun i => (hp i).toLp (φ i)) := by
    change (∑ i ∈ wilsonFeatureSet g L N, InnerProductSpace.rankOne ℝ
      (wilsonFeatureLp β haar i) (wilsonFeatureLp β haar i)) =
      (∑ i : WilsonFinFeatures g L N, InnerProductSpace.rankOne ℝ
        (wilsonFeatureLp β haar i.val) (wilsonFeatureLp β haar i.val))
    exact (Finset.sum_attach (s := wilsonFeatureSet g L N)
      (f := fun i => InnerProductSpace.rankOne ℝ (wilsonFeatureLp β haar i)
        (wilsonFeatureLp β haar i))).symm
  let D := wilsonTruncData (L := L) β haar N
  change ENNReal.ofReal (∫ x : ZMod M → WilsonSlice g L, (∏ i,
    WilsonTaylorTrunc β haar N (x i) (x (i+1))) ∂Measure.pi (fun _ => μ)) = _
  rw [cycleZMod_eq_cycleFin μ M]
  simp_rw [he]
  rw [periodicGramTrace μ φ hi M hM]
  exact finiteGramTraceSelected μ φ hp _ hT (wilsonTruncOp_symmetric β haar N)
    D.B (fun j => j.1) D.eigen D.finiteAbove M (by omega)

theorem rectangularWilsonPartition_spectralTrace {g : GaugeGroup} {L M : ℕ}
    [NeZero L] [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] (hM : 2 ≤ M) :
    ENNReal.ofReal (rectangularWilsonPartition g L M β haar) =
      ∑' k, (ENNReal.ofReal ((wilsonTransferData (L := L) β hβ haar).value k))^M := by
  have h₁ := (ENNReal.continuous_ofReal.tendsto _).comp
    (wilsonTruncatedCycle_tendsto_partition (L := L) (M := M) β hβ haar)
  have h₂ := (wilsonCompactMonotoneSpectralTrace (L := L) β hβ haar M hM).2.2
  exact tendsto_nhds_unique
    (h₁.congr (fun n => wilsonCycleTrunc_selected β hβ haar n hM)) h₂

end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonCycleTrunc_selected
#print axioms YangMills.PurityGap.rectangularWilsonPartition_spectralTrace
