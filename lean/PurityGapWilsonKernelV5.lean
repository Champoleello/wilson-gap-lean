import PurityGapWilsonCycleV3

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace YangMills.PurityGap

local instance publicGaugeCompact (g : GaugeGroup) : CompactSpace g.image := by
  let n := Fin (g.n + 1)
  have hc : IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_unitary (R := Matrix n n ℂ)) ?_
    apply (Metric.isBounded_closedBall (x := (0 : Matrix n n ℂ)) (r := 1)).subset
    intro U hU
    simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU
  haveI : CompactSpace (Matrix.unitaryGroup n ℂ) := isCompact_iff_compactSpace.mp hc
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

local instance publicGaugeSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  letI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  letI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem continuous_pubDefect (g : GaugeGroup) : Continuous (pubDefect g) := by
  unfold pubDefect Matrix.trace
  fun_prop

theorem continuous_sliceEnergy (g : GaugeGroup) (L : ℕ) [NeZero L] :
    Continuous (sliceEnergy (g := g) (L := L)) := by
  have hs (x : Spatial L) (i j : Fin 3) :
      Continuous (fun A : Spatial L × Fin 3 → g.image => spatialDefect A x i j) := by
    unfold spatialDefect
    apply (continuous_pubDefect g).comp
    fun_prop
  unfold sliceEnergy
  exact continuous_finsetSum _ fun x _ => ((hs x 0 1).add (hs x 0 2)).add (hs x 1 2)

theorem continuous_ribbonEnergy (g : GaugeGroup) (L : ℕ) [NeZero L] :
    Continuous (fun z : ((Spatial L × Fin 3 → g.image) ×
      (Spatial L × Fin 3 → g.image)) × (Spatial L → g.image) =>
      ribbonEnergy z.1.1 z.1.2 z.2) := by
  unfold ribbonEnergy
  apply continuous_finsetSum _
  intro x _
  apply continuous_finsetSum _
  intro i _
  apply (continuous_pubDefect g).comp
  fun_prop

def balancedRibbonWeight {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (A B : Spatial L × Fin 3 → g.image) (H : Spatial L → g.image) : ℝ :=
  Real.exp (-β * ((sliceEnergy A + sliceEnergy B) / 2 + ribbonEnergy A B H))

def publicWilsonKernel {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (haar : Measure g.image) (A B : Spatial L × Fin 3 → g.image) : ℝ :=
  ∫ H : Spatial L → g.image, balancedRibbonWeight β A B H ∂(Measure.pi fun _ => haar)

theorem rectangular_partition_kernel {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    rectangularWilsonPartition g L M β haar =
      ∫ U : SpatialSlices g.image L M,
        ∏ t : ZMod M, publicWilsonKernel β haar (U t) (U (t+1))
        ∂(Measure.pi fun _ => Measure.pi fun _ => haar) := by
  rw [rectangular_partition_balanced_cycle]
  let w : SpatialSlices g.image L M × TemporalSlices g.image L M → ℝ :=
    fun F => ∏ t : ZMod M, balancedRibbonWeight β (F.1 t) (F.1 (t+1)) (F.2 t)
  have hw : Continuous w := by
    unfold w
    apply continuous_finsetProd _
    intro t _
    unfold balancedRibbonWeight
    have ha := (continuous_sliceEnergy g L).comp
      (show Continuous (fun F : SpatialSlices g.image L M × TemporalSlices g.image L M => F.1 t) by fun_prop)
    have hb := (continuous_sliceEnergy g L).comp
      (show Continuous (fun F : SpatialSlices g.image L M × TemporalSlices g.image L M => F.1 (t+1)) by fun_prop)
    have hr := (continuous_ribbonEnergy g L).comp
      (show Continuous (fun F : SpatialSlices g.image L M × TemporalSlices g.image L M =>
        ((F.1 t, F.1 (t+1)), F.2 t)) by fun_prop)
    exact Real.continuous_exp.comp (continuous_const.mul (((ha.add hb).div_const 2).add hr))
  letI : Countable (ZMod M) := Finite.to_countable
  letI : Countable (Spatial L) := Finite.to_countable
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (Spatial L × Fin 3 → g.image) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (SpatialSlices g.image L M) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (TemporalSlices g.image L M) := Pi.opensMeasurableSpace
  have hi : Integrable w
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar)) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  change (∫ F, w F ∂((Measure.pi fun _ : ZMod M =>
      Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
      (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) = _
  rw [integral_prod w hi]
  apply integral_congr_ae
  filter_upwards with U
  unfold w publicWilsonKernel
  exact integral_fintype_prod_eq_prod
    (fun (t : ZMod M) (H : Spatial L → g.image) => balancedRibbonWeight β (U t) (U (t+1)) H)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.continuous_pubDefect
#print axioms YangMills.PurityGap.continuous_sliceEnergy
#print axioms YangMills.PurityGap.continuous_ribbonEnergy
#print axioms YangMills.PurityGap.rectangular_partition_kernel
