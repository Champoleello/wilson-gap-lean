import PublicWilson
import PurityGapRectangleHaarReuse

set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def rectFromPublic {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) :
    RectLinks g.image l.val l.val :=
  fun z => U (isotropicSiteEquiv l.val z.1,z.2)

theorem public_plaquette_exact {g : GaugeGroup} {l : ℕ+}
    (U : Configuration g l) (x : RectSite l.val l.val) (i j : Fin 4) :
    rectPlaquette (rectFromPublic U) x i j =
      plaquette U (isotropicSiteEquiv l.val x) i j := by
  simp only [rectPlaquette, rectFromPublic, plaquette, isotropic_step]

def rectangularWilsonEnergy {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (U : RectLinks g.image L M) : ℝ :=
  ∑ p : RectSite L M × Directions,
    (1 - ((rectPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
      ((g.n+1 : ℕ) : ℝ))

theorem public_energy_exact {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) :
    rectangularWilsonEnergy (rectFromPublic U) = wilsonEnergy U := by
  classical
  unfold rectangularWilsonEnergy wilsonEnergy
  simp_rw [public_plaquette_exact]
  exact ((isotropicSiteEquiv l.val).prodCongr (Equiv.refl Directions)).sum_comp
    (fun p : Site l × Directions =>
      (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
        ((g.n+1 : ℕ) : ℝ)))

noncomputable def publicToRectMeasurableEquiv (g : GaugeGroup) (l : ℕ+) :
    Configuration g l ≃ᵐ RectLinks g.image l.val l.val :=
  MeasurableEquiv.piCongrLeft (fun _ : RectSite l.val l.val × Fin 4 => g.image)
    (((isotropicSiteEquiv l.val).prodCongr (Equiv.refl (Fin 4))).symm)

theorem publicToRectHaar (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [SigmaFinite haar] :
    MeasurePreserving (publicToRectMeasurableEquiv g l)
      (Measure.pi fun _ => haar) (Measure.pi fun _ => haar) :=
  MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : RectSite l.val l.val × Fin 4 => haar)
    (((isotropicSiteEquiv l.val).prodCongr (Equiv.refl (Fin 4))).symm)

noncomputable def rectangularWilsonPartition (g : GaugeGroup) (L M : ℕ)
    [NeZero L] [NeZero M] (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U : RectLinks g.image L M, Real.exp (-β * rectangularWilsonEnergy U)
    ∂(Measure.pi fun _ => haar)

/-- Exact equality to the normalizing denominator actually used in PublicWilson.wilsonLaw. -/
theorem public_partition_exact (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [SigmaFinite haar] :
    rectangularWilsonPartition g l.val l.val β haar =
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
        ∂(Measure.pi fun _ => haar) := by
  unfold rectangularWilsonPartition
  let f : RectLinks g.image l.val l.val → ℝ :=
    fun U => Real.exp (-β * rectangularWilsonEnergy U)
  rw [← (publicToRectHaar g l haar).integral_comp' f]
  apply integral_congr_ae
  filter_upwards with U
  have hu : publicToRectMeasurableEquiv g l U = rectFromPublic U := by
    funext z
    let e := ((isotropicSiteEquiv l.val).prodCongr (Equiv.refl (Fin 4))).symm
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e
      (β := fun _ => g.image) U (e.symm z)
    rw [e.apply_symm_apply] at hh
    exact hh
  rw [hu]
  change Real.exp (-β * rectangularWilsonEnergy (rectFromPublic U)) =
    Real.exp (-β * wilsonEnergy U)
  rw [public_energy_exact]

noncomputable def rectangularSliceEquiv (g : GaugeGroup) (L M : ℕ)
    [NeZero L] [NeZero M] (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (SpatialSlices g.image L M × TemporalSlices g.image L M) ≃ᵐ
      RectLinks g.image L M where
  toEquiv := (rasterEquiv g.image L M).symm
  measurable_toFun := (rasterHaar haar).measurable
  measurable_invFun := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun xi =>
        measurable_pi_apply ((xi.1,t),xi.2.castSucc)
    · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun x =>
        measurable_pi_apply ((x,t),Fin.last 3)

/-- Product Haar on actual slice and temporal links, without gauge fixing or deleting the wrap. -/
theorem rectangular_partition_raster (g : GaugeGroup) (L M : ℕ)
    [NeZero L] [NeZero M] (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    rectangularWilsonPartition g L M β haar =
      ∫ F : SpatialSlices g.image L M × TemporalSlices g.image L M,
        Real.exp (-β * rectangularWilsonEnergy ((rasterEquiv g.image L M).symm F))
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar)) := by
  let e := rectangularSliceEquiv g L M haar
  have he : MeasurePreserving e _ _ := rasterHaar haar
  exact (he.integral_comp' (fun U => Real.exp (-β * rectangularWilsonEnergy U))).symm

end YangMills.PurityGap
#print axioms YangMills.PurityGap.public_energy_exact

#print axioms YangMills.PurityGap.public_partition_exact

#print axioms YangMills.PurityGap.rectangular_partition_raster

