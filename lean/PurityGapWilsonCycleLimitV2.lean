import PurityGapWilsonOperatorLimitV7
import CycleLimit

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace YangMills.PurityGap

theorem wilsonTruncatedCycle_tendsto_partition {g : GaugeGroup} {L M : ℕ}
    [NeZero L] [NeZero M] (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] :
    Tendsto (fun n => ∫ x : ZMod M → WilsonSlice g L,
      (∏ i, WilsonTaylorTrunc β haar n (x i) (x (i+1)))
      ∂Measure.pi (fun _ => wilsonSpatialHaar haar)) atTop
      (𝓝 (rectangularWilsonPartition g L M β haar)) := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : Countable (ZMod M) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (ZMod M → WilsonSlice g L) := Pi.opensMeasurableSpace
  let next := Equiv.addRight (1 : ZMod M)
  let K := WilsonTaylorTrunc (L := L) β haar
  let k := publicWilsonKernel (L := L) β haar
  have hu : TendstoUniformly (fun n (z : WilsonSlice g L × WilsonSlice g L) => K n z.1 z.2)
      (fun z => k z.1 z.2) atTop := WilsonTaylorTrunc_uniform_tendsto β hβ haar
  have hC (n : ℕ) : Continuous (fun z : WilsonSlice g L × WilsonSlice g L => K n z.1 z.2) :=
    continuous_wilsonTaylorTrunc_joint β hβ haar n
  have hk := hu.continuous (Eventually.of_forall hC).frequently
  obtain ⟨C,hC'⟩ := (isCompact_range hk).isBounded.exists_norm_le
  have hbound (x y : WilsonSlice g L) : ‖k x y‖ ≤ C := hC' _ ⟨(x,y),rfl⟩
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hbound (fun _ => 1) (fun _ => 1))
  have hone := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 hone
  rw [rectangular_partition_kernel]
  apply (tendsto_add_atTop_iff_nat N).1
  apply finiteCycleLimit μ next (fun n => K (n+N)) k (B := C+1) (by linarith)
  · intro n
    apply Continuous.aestronglyMeasurable
    apply continuous_finsetProd _
    intro t _
    change Continuous (fun x : ZMod M → WilsonSlice g L =>
      WilsonTaylorTrunc β haar (n+N) (x t) (x (next t)))
    simp_rw [WilsonTaylorTrunc_features β hβ]
    have ha := (continuous_apply t : Continuous (fun x : ZMod M → WilsonSlice g L => x t))
    have hb := (continuous_apply (next t) :
      Continuous (fun x : ZMod M → WilsonSlice g L => x (next t)))
    exact continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun w _ =>
      ((continuous_WilsonTaylorFeature β haar d w).comp ha).mul
        ((continuous_WilsonTaylorFeature β haar d w).comp hb)
  · intro n x y
    have hh := hN (n+N) (Nat.le_add_left N n) (x,y)
    have hdist : ‖K (n+N) x y - k x y‖ < 1 := by
      simpa only [dist_comm, dist_eq_norm] using hh
    calc
      _ ≤ ‖K (n+N) x y - k x y‖ + ‖k x y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (K (n+N) x y - k x y) (k x y)
      _ ≤ _ := by linarith [hbound x y]
  · intro x y
    exact (hu.tendsto_at (x,y)).comp (tendsto_add_atTop_nat N)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonTruncatedCycle_tendsto_partition
