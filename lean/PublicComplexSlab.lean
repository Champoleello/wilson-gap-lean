import WilsonPolynomialSlab

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace YangMills.PurityGap

theorem complexNormalizedDensityIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (O : X → ℂ) (hw : Measurable w) (hpos : ∀ x, 0 ≤ w x) (Z : ℝ) (hz : 0 < Z) :
    (∫ x, O x ∂μ.withDensity (fun x => ENNReal.ofReal (w x / Z))) =
      (Z⁻¹ : ℝ) • (∫ x, (w x : ℂ) * O x ∂μ) := by
  let f : X → ℝ≥0 := fun x => Real.toNNReal (w x / Z)
  have he : (fun x => ENNReal.ofReal (w x / Z)) = fun x => (f x : ℝ≥0∞) := rfl
  rw [he, integral_withDensity_eq_integral_smul]
  · have hh (x : X) : f x • O x = (Z⁻¹ : ℝ) • ((w x : ℂ) * O x) := by
      change ((f x : ℝ) : ℂ) * O x = ((Z⁻¹ : ℝ) : ℂ) * ((w x : ℂ) * O x)
      rw [Real.coe_toNNReal _ (div_nonneg (hpos x) hz.le),div_eq_mul_inv]
      push_cast
      ring
    simp_rw [hh]
    rw [integral_smul]
  · exact (hw.div_const Z).real_toNNReal

/-- Two ordered adjacent ribbons form a width-two slab; the shared slice
is integrated only once. -/
def composeSlabKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K J : X → X → ℂ) (A B : X) : ℂ :=
  ∫ C, K A C * J C B ∂μ

theorem composeSlabKernel_three {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (K J R : X → X → ℂ) (A B : X)
    (hi : Integrable (fun z : X × X => (K A z.1 * J z.1 z.2) * R z.2 B) (μ.prod μ)) :
    composeSlabKernel μ K (composeSlabKernel μ J R) A B =
      (∫ z : X × X, (K A z.1 * J z.1 z.2) * R z.2 B ∂μ.prod μ) := by
  rw [integral_prod _ hi]
  unfold composeSlabKernel
  apply integral_congr_ae
  filter_upwards with C
  simp_rw [mul_assoc, integral_const_mul]

def cylinderRead {σ : Type*} {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
    [IsProbabilityMeasure haar]
    (loc : σ → ZMod l.val) (read : σ → SpatialConfiguration g l.val →
      SpatialConfiguration g l.val → RibbonConfiguration g l.val → ℂ)
    (U : Configuration g l) (j : σ) : ℂ :=
  let F := publicRibbonCoordinates g l haar U
  read j (F.1 (loc j)) (F.1 (loc j+1)) (F.2 (loc j))

theorem publicWilsonPolynomialMoment {σ : Type*} (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (P : MvPolynomial σ ℂ) (loc : σ → ZMod l.val)
    (read : σ → SpatialConfiguration g l.val → SpatialConfiguration g l.val →
      RibbonConfiguration g l.val → ℂ)
    (hZ : 0 < rectangularWilsonPartition g l.val l.val β haar)
    (hw : Measurable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)))
    (hi : ∀ m ∈ P.support, Integrable (complexMarkedRibbonProduct β (ribbonMonomial loc read m))
      ((Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val => haar))) :
    (∫ U, P.eval (cylinderRead haar loc read U) ∂wilsonLaw g l β haar) =
      (rectangularWilsonPartition g l.val l.val β haar)⁻¹ •
      (∑ m ∈ P.support, P.coeff m *
        ∫ U : SpatialSlices g.image l.val l.val,
          (∏ t : ZMod l.val, complexMarkedKernel β haar (ribbonMonomial loc read m t) (U t) (U (t+1)))
          ∂(Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar)) := by
  unfold wilsonLaw
  dsimp only
  rw [← public_partition_exact g l β haar,
    complexNormalizedDensityIntegral _ _ _ hw (fun _ => (Real.exp_pos _).le) _ hZ,
    ← polynomialWilsonCycle β haar P loc read hi]
  congr 1
  let f : SpatialSlices g.image l.val l.val × TemporalSlices g.image l.val l.val → ℂ := fun F =>
    (∏ t : ZMod l.val, (balancedRibbonWeight β (F.1 t) (F.1 (t+1)) (F.2 t) : ℂ)) *
    P.eval (fun j => read j (F.1 (loc j)) (F.1 (loc j+1)) (F.2 (loc j)))
  change (∫ U, _ ∂_) = ∫ F, f F ∂_
  rw [← (publicRibbonCoordinates_measPres g l haar).integral_comp' f]
  apply integral_congr_ae
  filter_upwards with U
  have h := rectangular_density_balanced_cycle β (publicRibbonCoordinates g l haar U)
  rw [publicRibbonCoordinates_rect, public_energy_exact] at h
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  push_cast only [Complex.ofReal_prod] at hc
  change _ * P.eval (cylinderRead haar loc read U) = f (publicRibbonCoordinates g l haar U)
  rw [hc]
  rfl

theorem finiteMoment_is_registeredPolynomial {σ : Type*} {g : GaugeGroup}
    (C : WilsonFamily g) (k p n : ℕ) (labels : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator k))
    (P : Fin n → MvPolynomial σ ℂ)
    (loc : σ → ZMod (C.period p * C.denominator k).val)
    (read : σ → SpatialConfiguration g (C.period p * C.denominator k).val →
      SpatialConfiguration g (C.period p * C.denominator k).val →
      RibbonConfiguration g (C.period p * C.denominator k).val → ℂ)
    (h : ∀ i U, C.insertion k p (labels i) (x i) U =
      (P i).eval (@cylinderRead σ g (C.period p * C.denominator k) C.haar C.probability loc read U)) :
    C.finiteMoment k p labels x =
      ∫ U, (∏ i, P i).eval (@cylinderRead σ g (C.period p * C.denominator k) C.haar C.probability loc read U)
        ∂wilsonLaw g (C.period p * C.denominator k) (C.beta k p) C.haar := by
  unfold WilsonFamily.finiteMoment
  apply integral_congr_ae
  filter_upwards with U
  simp_rw [h]
  exact (map_prod (MvPolynomial.eval (@cylinderRead σ g (C.period p * C.denominator k) C.haar C.probability loc read U)) _ _).symm

def orientedRibbonLink {g : GaugeGroup} {L : ℕ} (x : Spatial L) (i : Fin 4)
    (A : SpatialConfiguration g L) (H : RibbonConfiguration g L) : g.image :=
  Fin.lastCases (H x) (fun d => A (x,d)) i

theorem orientedRibbonLink_public {g : GaugeGroup} {l : ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (U : Configuration g l) (x : Spatial l.val) (t : ZMod l.val) (i : Fin 4) :
    let F := publicRibbonCoordinates g l haar U
    orientedRibbonLink x i (F.1 t) (F.2 t) =
       U (isotropicSiteEquiv l.val (x,t),i) := by
  dsimp only
  have h := congrFun (publicRibbonCoordinates_rect haar U) ((x,t),i)
  exact h

theorem cylinderReadFromActualLinks {σ : Type*} {g : GaugeGroup} {l : ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar] (U : Configuration g l)
    (z : σ → RectSite l.val l.val × Fin 4) (f : σ → g.image → ℂ) (j : σ) :
    cylinderRead haar (fun j => (z j).1.2)
      (fun j A _ H => f j (orientedRibbonLink (z j).1.1 (z j).2 A H)) U j =
      f j (U (isotropicSiteEquiv l.val (z j).1,(z j).2)) := by
  change f j (orientedRibbonLink (z j).1.1 (z j).2 _ _) = _
  rw [orientedRibbonLink_public]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.complexNormalizedDensityIntegral
#print axioms YangMills.PurityGap.composeSlabKernel_three

#print axioms YangMills.PurityGap.publicWilsonPolynomialMoment
#print axioms YangMills.PurityGap.finiteMoment_is_registeredPolynomial

#print axioms YangMills.PurityGap.cylinderReadFromActualLinks
