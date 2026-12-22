import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Pi

namespace YangMills.PurityGap

abbrev Spatial (L : ℕ) := Fin 3 → ZMod L
abbrev RectSite (L M : ℕ) := Spatial L × ZMod M
abbrev RectLinks (G : Type*) (L M : ℕ) := (RectSite L M × Fin 4) → G
abbrev SpatialSlices (G : Type*) (L M : ℕ) := ZMod M → (Spatial L × Fin 3 → G)
abbrev TemporalSlices (G : Type*) (L M : ℕ) := ZMod M → (Spatial L → G)

def rasterEquiv (G : Type*) (L M : ℕ) :
    RectLinks G L M ≃ SpatialSlices G L M × TemporalSlices G L M where
  toFun U := (fun t xi => U ((xi.1,t),xi.2.castSucc), fun t x => U ((x,t),Fin.last 3))
  invFun F := fun z => Fin.lastCases (F.2 z.1.2 z.1.1)
    (fun i => F.1 z.1.2 (z.1.1,i)) z.2
  left_inv U := by
    funext z
    obtain ⟨⟨x,t⟩,d⟩ := z
    refine Fin.lastCases ?_ (fun i => ?_) d <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv F := by
    apply Prod.ext <;> funext t z <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

def rectStep {L M : ℕ} (x : RectSite L M) (d : Fin 4) : RectSite L M :=
  Fin.lastCases (x.1, x.2+1) (fun i => (x.1 + Pi.single i 1,x.2)) d

def rectPlaquette {G : Type*} [Group G] {L M : ℕ}
    (U : RectLinks G L M) (x : RectSite L M) (d e : Fin 4) : G :=
  U (x,d) * (U (rectStep x d,e) *
    ((U (rectStep x e,d))⁻¹ * (U (x,e))⁻¹))

theorem temporal_ribbon_raster {G : Type*} [Group G] {L M : ℕ}
    (F : SpatialSlices G L M × TemporalSlices G L M)
    (x : Spatial L) (t : ZMod M) (i : Fin 3) :
    rectPlaquette ((rasterEquiv G L M).symm F) (x,t) i.castSucc (Fin.last 3) =
      F.1 t (x,i) * (F.2 t x * F.1 (t+1) (x,i) *
        (F.2 t (x + Pi.single i 1))⁻¹)⁻¹ := by
  simp only [rectPlaquette, rectStep, rasterEquiv, Equiv.coe_fn_symm_mk,
    Fin.lastCases_last, Fin.lastCases_castSucc, Prod.fst, Prod.snd, mul_inv_rev, inv_inv, mul_assoc]

theorem spatial_face_raster {G : Type*} [Group G] {L M : ℕ}
    (F : SpatialSlices G L M × TemporalSlices G L M)
    (x : Spatial L) (t : ZMod M) (i j : Fin 3) :
    rectPlaquette ((rasterEquiv G L M).symm F) (x,t) i.castSucc j.castSucc =
      F.1 t (x,i) * (F.1 t (x + Pi.single i 1,j) *
        ((F.1 t (x + Pi.single j 1,i))⁻¹ * (F.1 t (x,j))⁻¹)) := by
  simp only [rectPlaquette, rectStep, rasterEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Prod.fst, Prod.snd]

def isotropicSiteEquiv (L : ℕ) : RectSite L L ≃ (Fin 4 → ZMod L) where
  toFun x := Fin.lastCases x.2 x.1
  invFun y := (fun i => y i.castSucc,y (Fin.last 3))
  left_inv x := by
    apply Prod.ext
    · funext i
      change Fin.lastCases x.2 x.1 i.castSucc = x.1 i
      simp only [Fin.lastCases_castSucc]
    · change Fin.lastCases x.2 x.1 (Fin.last 3) = x.2
      simp only [Fin.lastCases_last]
  right_inv y := by
    funext d
    refine Fin.lastCases ?_ (fun i => ?_) d <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

theorem isotropic_step {L : ℕ} (x : RectSite L L) (d : Fin 4) :
    isotropicSiteEquiv L (rectStep x d) =
      isotropicSiteEquiv L x + Pi.single d 1 := by
  classical
  funext e
  refine Fin.lastCases ?_ (fun i => ?_) d
  · refine Fin.lastCases ?_ (fun j => ?_) e
    · simp only [isotropicSiteEquiv, Equiv.coe_fn_mk, rectStep, Fin.lastCases_last,
        Pi.add_apply, Pi.single_eq_same]
    · simp only [isotropicSiteEquiv, Equiv.coe_fn_mk, rectStep, Fin.lastCases_last,
        Fin.lastCases_castSucc, Pi.add_apply, Pi.single_apply, if_neg (Fin.castSucc_ne_last j), add_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) e
    · simp only [isotropicSiteEquiv, Equiv.coe_fn_mk, rectStep, Fin.lastCases_last,
        Fin.lastCases_castSucc, Pi.add_apply, Pi.single_apply, if_neg (Ne.symm (Fin.castSucc_ne_last i)), add_zero]
    · simp only [isotropicSiteEquiv, Equiv.coe_fn_mk, rectStep, Fin.lastCases_castSucc,
        Pi.add_apply, Pi.single_apply, Fin.castSucc_inj]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.isotropic_step

#print axioms YangMills.PurityGap.rasterEquiv
#print axioms YangMills.PurityGap.temporal_ribbon_raster
#print axioms YangMills.PurityGap.spatial_face_raster
