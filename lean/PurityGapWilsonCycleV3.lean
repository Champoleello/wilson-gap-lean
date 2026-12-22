import PurityGapPublicAdapterV6

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def pubDefect (g : GaugeGroup) (p : g.image) : ℝ :=
  1 - p.val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

def direction6 : Fin 6 → Directions :=
  ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(1,2), by decide⟩,
    ⟨(0,3), by decide⟩, ⟨(1,3), by decide⟩, ⟨(2,3), by decide⟩]

theorem direction6_bijective : Function.Bijective direction6 := by decide

def spatialDefect {g : GaugeGroup} {L : ℕ}
    (A : Spatial L × Fin 3 → g.image) (x : Spatial L) (i j : Fin 3) : ℝ :=
  pubDefect g (A (x,i) * (A (x + Pi.single i 1,j) *
    ((A (x + Pi.single j 1,i))⁻¹ * (A (x,j))⁻¹)))

def sliceEnergy {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A : Spatial L × Fin 3 → g.image) : ℝ :=
  ∑ x, (spatialDefect A x 0 1 + spatialDefect A x 0 2 + spatialDefect A x 1 2)

def ribbonEnergy {g : GaugeGroup} {L : ℕ} [NeZero L]
    (A B : Spatial L × Fin 3 → g.image) (H : Spatial L → g.image) : ℝ :=
  ∑ x, ∑ i : Fin 3, pubDefect g
    (A (x,i) * (H x * B (x,i) * (H (x + Pi.single i 1))⁻¹)⁻¹)

theorem rectangular_energy_raster {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (F : SpatialSlices g.image L M × TemporalSlices g.image L M) :
    rectangularWilsonEnergy ((rasterEquiv g.image L M).symm F) =
      ∑ t : ZMod M, (sliceEnergy (F.1 t) + ribbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t)) := by
  classical
  unfold rectangularWilsonEnergy
  change (∑ p : RectSite L M × Directions, pubDefect g
    (rectPlaquette ((rasterEquiv g.image L M).symm F) p.1 p.2.val.1 p.2.val.2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold sliceEnergy ribbonEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (Equiv.ofBijective direction6 direction6_bijective).sum_comp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [direction6]
  have h01 := spatial_face_raster F x t 0 1
  have h02 := spatial_face_raster F x t 0 2
  have h12 := spatial_face_raster F x t 1 2
  have h03 := temporal_ribbon_raster F x t 0
  have h13 := temporal_ribbon_raster F x t 1
  have h23 := temporal_ribbon_raster F x t 2
  change rectPlaquette _ (x,t) 0 1 = _ at h01
  change rectPlaquette _ (x,t) 0 2 = _ at h02
  change rectPlaquette _ (x,t) 1 2 = _ at h12
  change rectPlaquette _ (x,t) 0 3 = _ at h03
  change rectPlaquette _ (x,t) 1 3 = _ at h13
  change rectPlaquette _ (x,t) 2 3 = _ at h23
  rw [h01, h02, h12, h03, h13, h23]
  simp only [spatialDefect, add_comm t (1 : ZMod M)]
  ring

theorem rectangular_density_cycle {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (F : SpatialSlices g.image L M × TemporalSlices g.image L M) :
    Real.exp (-β * rectangularWilsonEnergy ((rasterEquiv g.image L M).symm F)) =
      ∏ t : ZMod M, Real.exp (-β *
        (sliceEnergy (F.1 t) + ribbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t))) := by
  rw [rectangular_energy_raster, ← Real.exp_sum, Finset.mul_sum]

theorem rectangular_density_balanced_cycle {g : GaugeGroup} {L M : ℕ}
    [NeZero L] [NeZero M] (β : ℝ)
    (F : SpatialSlices g.image L M × TemporalSlices g.image L M) :
    Real.exp (-β * rectangularWilsonEnergy ((rasterEquiv g.image L M).symm F)) =
      ∏ t : ZMod M, Real.exp (-β *
        ((sliceEnergy (F.1 t) + sliceEnergy (F.1 (t+1))) / 2 +
          ribbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t))) := by
  rw [rectangular_energy_raster, ← Real.exp_sum, ← Finset.mul_sum]
  have h : (∑ t : ZMod M, sliceEnergy (F.1 (t+1))) = ∑ t : ZMod M, sliceEnergy (F.1 t) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun t => sliceEnergy (F.1 t))
  congr 1
  simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, h]
  ring

theorem rectangular_partition_balanced_cycle (g : GaugeGroup) (L M : ℕ)
    [NeZero L] [NeZero M] (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    rectangularWilsonPartition g L M β haar =
      ∫ F : SpatialSlices g.image L M × TemporalSlices g.image L M,
        ∏ t : ZMod M, Real.exp (-β *
          ((sliceEnergy (F.1 t) + sliceEnergy (F.1 (t+1))) / 2 +
            ribbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t)))
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar)) := by
  rw [rectangular_partition_raster]
  exact integral_congr_ae (Filter.Eventually.of_forall (rectangular_density_balanced_cycle β))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.rectangular_energy_raster
#print axioms YangMills.PurityGap.rectangular_density_cycle
#print axioms YangMills.PurityGap.rectangular_density_balanced_cycle

#print axioms YangMills.PurityGap.rectangular_partition_balanced_cycle

