import WilsonInsertedCycle
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace YangMills.PurityGap

variable {σ X : Type*}

theorem polynomialRibbonDecomposition {I : Type*} [Fintype I] [DecidableEq I]
    (P : MvPolynomial σ ℂ) (loc : σ → I) (v : σ → X → ℂ) (x : I → X) :
    P.eval (fun j => v j (x (loc j))) =
      ∑ m ∈ P.support, P.coeff m *
        ∏ t : I, ∏ j ∈ m.support.filter (fun j => loc j = t), v j (x t) ^ m j := by
  classical
  rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_eq]
  change (∑ m ∈ P.support, P.coeff m *
      ∏ j ∈ m.support, v j (x (loc j)) ^ m j) = _
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  rw [← Finset.prod_fiberwise m.support loc]
  apply Finset.prod_congr rfl
  intro t _
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem finiteProductRibbonDecomposition {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset σ) (loc : σ → I) (v : σ → X → ℂ) (x : I → X) :
    (∏ j ∈ S, v j (x (loc j))) =
      ∏ t : I, ∏ j ∈ S.filter (fun j => loc j = t), v j (x t) := by
  rw [← Finset.prod_fiberwise S loc]
  apply Finset.prod_congr rfl
  intro t _
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

def complexMarkedKernel {g : GaugeGroup} {L : ℕ} [NeZero L] (β : ℝ)
    (haar : Measure g.image) (O : SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℂ) (A B : SpatialConfiguration g L) : ℂ :=
  ∫ H, (balancedRibbonWeight β A B H : ℂ) * O A B H ∂(Measure.pi fun _ => haar)

def complexMarkedRibbonProduct {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (O : ZMod M → SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℂ)
    (F : SpatialSlices g.image L M × TemporalSlices g.image L M) : ℂ :=
  ∏ t : ZMod M, (balancedRibbonWeight β (F.1 t) (F.1 (t+1)) (F.2 t) : ℂ) *
    O t (F.1 t) (F.1 (t+1)) (F.2 t)

theorem complexMarkedRibbonFubini {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (O : ZMod M → SpatialConfiguration g L → SpatialConfiguration g L →
      RibbonConfiguration g L → ℂ)
    (hi : Integrable (complexMarkedRibbonProduct β O)
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) :
    (∫ F, complexMarkedRibbonProduct β O F
      ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) =
    ∫ U : SpatialSlices g.image L M,
      (∏ t : ZMod M, complexMarkedKernel β haar (O t) (U t) (U (t+1)))
      ∂(Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar) := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with U
  exact integral_fintype_prod_eq_prod
    (fun (t : ZMod M) (H : RibbonConfiguration g L) =>
      (balancedRibbonWeight β (U t) (U (t+1)) H : ℂ) * O t (U t) (U (t+1)) H)

inductive RibbonFace (L : ℕ)
  | spatial (x : Spatial L) (i j : Fin 3)
  | temporal (x : Spatial L) (i : Fin 3)

def ribbonFaceValue {g : GaugeGroup} {L : ℕ} (f : RibbonFace L)
    (A B : SpatialConfiguration g L) (H : RibbonConfiguration g L) : ℝ :=
  match f with
  | .spatial x i j => spatialDefect A x i j
  | .temporal x i => temporalFaceMark x i A B H

theorem ribbonFaceValue_spatial_public {g : GaugeGroup} {l : ℕ+}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    (U : Configuration g l) (x : Spatial l.val) (t : ZMod l.val) (i j : Fin 3) :
    let F := publicRibbonCoordinates g l haar U
    ribbonFaceValue (.spatial x i j) (F.1 t) (F.1 (t+1)) (F.2 t) =
       pubDefect g (plaquette U (isotropicSiteEquiv l.val (x,t)) i.castSucc j.castSucc) := by
  dsimp only [ribbonFaceValue,spatialDefect]
  rw [← spatial_face_raster,publicRibbonCoordinates_rect,public_plaquette_exact]

def ribbonMonomial {g : GaugeGroup} {L M : ℕ}
    (loc : σ → ZMod M) (read : σ → SpatialConfiguration g L →
      SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (m : σ →₀ ℕ) (t : ZMod M) (A B : SpatialConfiguration g L)
    (H : RibbonConfiguration g L) : ℂ :=
  ∏ j ∈ m.support.filter (fun j => loc j = t), read j A B H ^ m j

theorem polynomialWilsonCycle {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (P : MvPolynomial σ ℂ) (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (hi : ∀ m ∈ P.support, Integrable (complexMarkedRibbonProduct β (ribbonMonomial loc read m))
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) :
    (∫ F : SpatialSlices g.image L M × TemporalSlices g.image L M,
      (∏ t : ZMod M, (balancedRibbonWeight β (F.1 t) (F.1 (t+1)) (F.2 t) : ℂ)) *
      P.eval (fun j => read j (F.1 (loc j)) (F.1 (loc j+1)) (F.2 (loc j)))
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar))) =
      ∑ m ∈ P.support, P.coeff m *
        ∫ U : SpatialSlices g.image L M,
          (∏ t : ZMod M, complexMarkedKernel β haar (ribbonMonomial loc read m t) (U t) (U (t+1)))
          ∂(Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar) := by
  classical
  calc
    _ = ∫ F, ∑ m ∈ P.support, P.coeff m * complexMarkedRibbonProduct β (ribbonMonomial loc read m) F
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => haar)) := by
      apply integral_congr_ae
      filter_upwards with F
      rw [polynomialRibbonDecomposition P loc
        (fun j (z : (SpatialConfiguration g L × SpatialConfiguration g L) × RibbonConfiguration g L) =>
          read j z.1.1 z.1.2 z.2)
        (fun t => ((F.1 t,F.1 (t+1)),F.2 t)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [complexMarkedRibbonProduct,Finset.prod_mul_distrib]
      simp only [ribbonMonomial]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun m hm => (hi m hm).const_mul _)]
      apply Finset.sum_congr rfl
      intro m hm
      rw [integral_const_mul,complexMarkedRibbonFubini β haar _ (hi m hm)]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.polynomialRibbonDecomposition
#print axioms YangMills.PurityGap.finiteProductRibbonDecomposition
#print axioms YangMills.PurityGap.complexMarkedRibbonFubini

#print axioms YangMills.PurityGap.ribbonFaceValue_spatial_public
#print axioms YangMills.PurityGap.polynomialWilsonCycle
