import PurityGapWilsonFeatureL2
import KernelL2Norm

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace YangMills.PurityGap

abbrev WilsonFeatureIndex (g : GaugeGroup) (L : ℕ) :=
  Σ d : ℕ, Fin d → SliceCoords g L

def wilsonFeatureSet (g : GaugeGroup) (L N : ℕ) [NeZero L] :
    Finset (WilsonFeatureIndex g L) :=
  (Finset.range N).sigma (fun _ => Finset.univ)

abbrev WilsonHilbert (g : GaugeGroup) (L : ℕ) [NeZero L] (haar : Measure g.image) :=
  Lp ℝ 2 (wilsonSpatialHaar (L := L) haar)

def wilsonFeatureLp {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (i : WilsonFeatureIndex g L) : WilsonHilbert g L haar :=
  (memLp_WilsonTaylorFeature β haar i.1 i.2).toLp _

theorem wilsonFeatureLp_ae {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (i : WilsonFeatureIndex g L) :
    (wilsonFeatureLp β haar i : WilsonSlice g L → ℝ) =ᵐ[wilsonSpatialHaar haar]
      WilsonTaylorFeature β haar i.1 i.2 :=
  (memLp_WilsonTaylorFeature β haar i.1 i.2).coeFn_toLp

def wilsonTruncOp {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (N : ℕ) :
    WilsonHilbert g L haar →L[ℝ] WilsonHilbert g L haar := by
  letI : IsProbabilityMeasure (wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  exact featureOperator (wilsonSpatialHaar haar) (wilsonFeatureSet g L N)
    (wilsonFeatureLp β haar)

theorem wilsonTruncOp_rep {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ) (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (N : ℕ) (f : WilsonHilbert g L haar) :
    (fun x => (wilsonTruncOp β haar N f) x) =ᵐ[wilsonSpatialHaar haar]
      (fun x => ∫ y, WilsonTaylorTrunc β haar N x y * f y ∂(wilsonSpatialHaar haar)) := by
  classical
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let s := wilsonFeatureSet g L N
  let φ := wilsonFeatureLp (g := g) (L := L) β haar
  have hc : ∀ᵐ x ∂μ, ∀ i ∈ s, φ i x = WilsonTaylorFeature β haar i.1 i.2 x :=
    (ae_ball_iff s.countable_toSet).2 fun i _ => wilsonFeatureLp_ae β haar i
  filter_upwards [featureOperator_rep μ s φ f, hc] with x hx hcx
  change (featureOperator μ s φ f) x = _
  rw [hx]
  apply integral_congr_ae
  filter_upwards [hc] with y hcy
  congr 1
  rw [WilsonTaylorTrunc_features β hβ]
  calc
    (∑ i ∈ s, φ i x * φ i y) =
      ∑ i ∈ s, WilsonTaylorFeature β haar i.1 i.2 x * WilsonTaylorFeature β haar i.1 i.2 y := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcx i hi, hcy i hi]
    _ = _ := Finset.sum_sigma _ _ _

theorem wilsonTruncOp_positive {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (N : ℕ)
    (f : WilsonHilbert g L haar) :
    0 ≤ inner ℝ f (wilsonTruncOp β haar N f) := by
  letI : IsProbabilityMeasure (wilsonSpatialHaar (L := L) haar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  exact featureOperator_positive (wilsonSpatialHaar haar) (wilsonFeatureSet g L N)
    (wilsonFeatureLp β haar) f

end YangMills.PurityGap
#print axioms YangMills.PurityGap.wilsonTruncOp_rep
#print axioms YangMills.PurityGap.wilsonTruncOp_positive
