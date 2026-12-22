import PurityGapWilsonKernelV5
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace YangMills.PurityGap

abbrev SpatialConfiguration (g : GaugeGroup) (L : ℕ) := Spatial L × Fin 3 → g.image
abbrev RibbonConfiguration (g : GaugeGroup) (L : ℕ) := Spatial L → g.image

def markedWilsonKernel {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (haar : Measure g.image) (O : SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℝ) (A B : SpatialConfiguration g L) : ℝ :=
  ∫ H, balancedRibbonWeight β A B H * O A B H ∂(Measure.pi fun _ => haar)

@[simp] theorem markedWilsonKernel_one {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (haar : Measure g.image) (A B : SpatialConfiguration g L) :
    markedWilsonKernel β haar (fun _ _ _ => 1) A B = publicWilsonKernel β haar A B := by
  simp [markedWilsonKernel,publicWilsonKernel]

def markedRibbonProduct {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (O : ZMod M → SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℝ)
    (F : SpatialSlices g.image L M × TemporalSlices g.image L M) : ℝ :=
  ∏ t : ZMod M, balancedRibbonWeight β (F.1 t) (F.1 (t+1)) (F.2 t) *
    O t (F.1 t) (F.1 (t+1)) (F.2 t)

theorem markedRibbonFubini {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (O : ZMod M → SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℝ)
    (hi : Integrable (markedRibbonProduct β O)
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) :
    (∫ F, markedRibbonProduct β O F
      ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) =
    ∫ U : SpatialSlices g.image L M,
      (∏ t : ZMod M, markedWilsonKernel β haar (O t) (U t) (U (t+1)))
      ∂(Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar) := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with U
  exact integral_fintype_prod_eq_prod
    (fun (t : ZMod M) (H : RibbonConfiguration g L) =>
      balancedRibbonWeight β (U t) (U (t+1)) H * O t (U t) (U (t+1)) H)

theorem realNormalizedDensityIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w O : X → ℝ) (hw : Measurable w) (hpos : ∀ x, 0 ≤ w x) (Z : ℝ) (hz : 0 < Z) :
    (∫ x, O x ∂μ.withDensity (fun x => ENNReal.ofReal (w x / Z))) =
      Z⁻¹ * (∫ x, w x * O x ∂μ) := by
  let f : X → ℝ≥0 := fun x => Real.toNNReal (w x / Z)
  have he : (fun x => ENNReal.ofReal (w x / Z)) = fun x => (f x : ℝ≥0∞) := by
    funext x
    rfl
  rw [he, integral_withDensity_eq_integral_smul]
  · have hh (x : X) : f x • O x = Z⁻¹ * (w x * O x) := by
      change ((f x : ℝ) * O x) = _
      rw [Real.coe_toNNReal _ (div_nonneg (hpos x) hz.le),div_eq_mul_inv]
      ring
    simp_rw [hh]
    rw [integral_const_mul]
  · exact (hw.div_const Z).real_toNNReal

def publicRibbonCoordinates (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] :
    Configuration g l ≃ᵐ SpatialSlices g.image l.val l.val × TemporalSlices g.image l.val l.val :=
  (publicToRectMeasurableEquiv g l).trans (rectangularSliceEquiv g l.val l.val haar).symm

theorem publicRibbonCoordinates_measPres (g : GaugeGroup) (l : ℕ+)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    MeasurePreserving (publicRibbonCoordinates g l haar)
      (Measure.pi fun _ => haar)
      ((Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val => haar)) := by
  let e := rectangularSliceEquiv g l.val l.val haar
  have he : MeasurePreserving e _ _ := rasterHaar haar
  exact (he.symm).comp (publicToRectHaar g l haar)

theorem publicRibbonCoordinates_rect {g : GaugeGroup} {l : ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar] (U : Configuration g l) :
    (rasterEquiv g.image l.val l.val).symm (publicRibbonCoordinates g l haar U) =
      rectFromPublic U := by
  let e := rectangularSliceEquiv g l.val l.val haar
  change e (e.symm (publicToRectMeasurableEquiv g l U)) = rectFromPublic U
  rw [e.apply_symm_apply]
  funext z
  let a := ((isotropicSiteEquiv l.val).prodCongr (Equiv.refl (Fin 4))).symm
  have h := MeasurableEquiv.piCongrLeft_apply_apply a
    (β := fun _ => g.image) U (a.symm z)
  rw [a.apply_symm_apply] at h
  exact h

def publicRibbonObservable (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar]
    (O : ZMod l.val → SpatialConfiguration g l.val → SpatialConfiguration g l.val →
      RibbonConfiguration g l.val → ℝ) (U : Configuration g l) : ℝ :=
  let F := publicRibbonCoordinates g l haar U
  ∏ t : ZMod l.val, O t (F.1 t) (F.1 (t+1)) (F.2 t)

theorem publicWilsonMarkedCycle (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (O : ZMod l.val → SpatialConfiguration g l.val → SpatialConfiguration g l.val →
      RibbonConfiguration g l.val → ℝ)
    (hZ : 0 < rectangularWilsonPartition g l.val l.val β haar)
    (hw : Measurable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)))
    (hi : Integrable (markedRibbonProduct β O)
      ((Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val => haar))) :
    (∫ U, publicRibbonObservable g l haar O U ∂wilsonLaw g l β haar) =
      (rectangularWilsonPartition g l.val l.val β haar)⁻¹ *
      (∫ U : SpatialSlices g.image l.val l.val,
        (∏ t : ZMod l.val, markedWilsonKernel β haar (O t) (U t) (U (t+1)))
        ∂(Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar)) := by
  unfold wilsonLaw
  dsimp only
  rw [← public_partition_exact g l β haar]
  rw [realNormalizedDensityIntegral _ _ _ hw (fun _ => (Real.exp_pos _).le) _ hZ,
      ← markedRibbonFubini β haar O hi]
  congr 1
  rw [← (publicRibbonCoordinates_measPres g l haar).integral_comp'
    (markedRibbonProduct β O)]
  apply integral_congr_ae
  filter_upwards with U
  have h := rectangular_density_balanced_cycle β (publicRibbonCoordinates g l haar U)
  rw [publicRibbonCoordinates_rect, public_energy_exact] at h
  unfold publicRibbonObservable markedRibbonProduct balancedRibbonWeight
  rw [h, Finset.prod_mul_distrib]

def temporalFaceMark {g : GaugeGroup} {L : ℕ} (x : Spatial L) (i : Fin 3)
    (A B : SpatialConfiguration g L) (H : RibbonConfiguration g L) : ℝ :=
  pubDefect g (A (x,i) * (H x * B (x,i) * (H (x+Pi.single i 1))⁻¹)⁻¹)

theorem temporalFaceMark_public {g : GaugeGroup} {l : ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (U : Configuration g l) (x : Spatial l.val) (t : ZMod l.val) (i : Fin 3) :
    let F := publicRibbonCoordinates g l haar U
    temporalFaceMark x i (F.1 t) (F.1 (t+1)) (F.2 t) =
      pubDefect g (plaquette U (isotropicSiteEquiv l.val (x,t)) i.castSucc (Fin.last 3)) := by
  dsimp only
  unfold temporalFaceMark
  rw [← temporal_ribbon_raster, publicRibbonCoordinates_rect, public_plaquette_exact]

def ribbonMarkAt {g : GaugeGroup} {L M : ℕ}
    (t₀ : ZMod M) (O : SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℝ)
    (t : ZMod M) (A B : SpatialConfiguration g L) (H : RibbonConfiguration g L) : ℝ :=
  if t = t₀ then O A B H else 1

theorem markedWilsonKernel_off_support {g : GaugeGroup} {L M : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) (t t₁ t₂ : ZMod M)
    (h₁ : t ≠ t₁) (h₂ : t ≠ t₂)
    (O₁ O₂ : SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℝ)
    (A B : SpatialConfiguration g L) :
    markedWilsonKernel β haar
      (fun A B H => ribbonMarkAt t₁ O₁ t A B H * ribbonMarkAt t₂ O₂ t A B H) A B =
      publicWilsonKernel β haar A B := by
  simp [ribbonMarkAt,h₁,h₂]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.markedRibbonFubini
#print axioms YangMills.PurityGap.realNormalizedDensityIntegral

#print axioms YangMills.PurityGap.publicWilsonMarkedCycle

#print axioms YangMills.PurityGap.temporalFaceMark_public
#print axioms YangMills.PurityGap.markedWilsonKernel_off_support
