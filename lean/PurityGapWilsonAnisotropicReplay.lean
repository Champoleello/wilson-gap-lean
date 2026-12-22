import PurityGapWilsonKernelV5

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix
namespace YangMills.PurityGap

abbrev ASite (n : Axis → ℕ+) := (i : Axis) → ZMod (n i).val
abbrev ALinks (g : GaugeGroup) (n : Axis → ℕ+) := (ASite n × Axis) → g.image
def aStep {n : Axis → ℕ+} (x : ASite n) (i : Axis) : ASite n := x + Pi.single i 1
def aPlaquette {g : GaugeGroup} {n : Axis → ℕ+} (U : ALinks g n)
    (x : ASite n) (i j : Axis) : g.image :=
  U (x,i) * (U (aStep x i,j) * ((U (aStep x j,i))⁻¹ * (U (x,j))⁻¹))
private theorem dependentCast {α : Type*} {B : α → Type*} (x : ∀ i, B i)
    {i j : α} (h : i = j) : cast (congrArg B h) (x i) = x j := by cases h; rfl

def aSitePerm (n : Axis → ℕ+) (e : Equiv.Perm Axis) : ASite n ≃ ASite (n ∘ e) :=
  { toFun := fun x i => x (e i)
    invFun := fun y i => cast (by simp) (y (e.symm i))
    left_inv := fun x => by funext i; exact dependentCast x (e.apply_symm_apply i)
    right_inv := fun y => by funext i; exact dependentCast y (e.symm_apply_apply i) }
theorem aSitePerm_apply (n : Axis → ℕ+) (e : Equiv.Perm Axis) (x : ASite n) (i : Axis) :
    aSitePerm n e x i = x (e i) := by
  rfl
theorem aStep_perm (n : Axis → ℕ+) (e : Equiv.Perm Axis) (x : ASite n) (i : Axis) :
    aStep (aSitePerm n e x) i = aSitePerm n e (aStep x (e i)) := by
  funext j
  simp only [aStep, Pi.add_apply, aSitePerm_apply]
  by_cases h : j = i
  · subst j; simp; rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (e.injective h'))]
    rfl

def aLinkPerm (n : Axis → ℕ+) (e : Equiv.Perm Axis) :
    (ASite n × Axis) ≃ (ASite (n ∘ e) × Axis) :=
  (aSitePerm n e).prodCongr e.symm

def aConfigPerm (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis) :
    ALinks g n ≃ᵐ ALinks g (n ∘ e) :=
  MeasurableEquiv.piCongrLeft (fun _ : ASite (n ∘ e) × Axis => g.image) (aLinkPerm n e)

theorem aConfigPerm_apply (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis)
    (U : ALinks g n) (z : ASite n × Axis) :
    aConfigPerm g n e U (aLinkPerm n e z) = U z :=
  MeasurableEquiv.piCongrLeft_apply_apply _ _ _

theorem aPlaquette_perm (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis)
    (U : ALinks g n) (x : ASite n) (i j : Axis) :
    aPlaquette (aConfigPerm g n e U) (aSitePerm n e x) (e.symm i) (e.symm j)
      = aPlaquette U x i j := by
  unfold aPlaquette
  rw [aStep_perm, aStep_perm, e.apply_symm_apply, e.apply_symm_apply]
  exact congrArg₂ (· * ·) (aConfigPerm_apply g n e U (x,i))
    (congrArg₂ (· * ·) (aConfigPerm_apply g n e U (aStep x i,j))
      (congrArg₂ (· * ·) (congrArg Inv.inv (aConfigPerm_apply g n e U (aStep x j,i)))
        (congrArg Inv.inv (aConfigPerm_apply g n e U (x,j)))))

def aDefect (g : GaugeGroup) (u : g.image) : ℝ :=
  1 - u.val.val.trace.re / ((g.n+1 : ℕ) : ℝ)

theorem aDefect_inv (g : GaugeGroup) (u : g.image) : aDefect g u⁻¹ = aDefect g u := by
  unfold aDefect
  change 1 - (u.val.valᴴ).trace.re / _ = _
  rw [Matrix.trace_conjTranspose]
  rfl

theorem aDefect_one (g : GaugeGroup) : aDefect g 1 = 0 := by
  have hn : (0 : ℝ) < ((g.n+1 : ℕ) : ℝ) := by positivity
  simp [aDefect, Matrix.trace_one, show (↑g.n : ℝ) + 1 ≠ 0 by positivity]

theorem aPlaquette_rev (g : GaugeGroup) (n : Axis → ℕ+) (U : ALinks g n)
    (x : ASite n) (i j : Axis) : aPlaquette U x j i = (aPlaquette U x i j)⁻¹ := by
  simp only [aPlaquette, mul_inv_rev, inv_inv, mul_assoc]

theorem aPlaquette_diag (g : GaugeGroup) (n : Axis → ℕ+) (U : ALinks g n)
    (x : ASite n) (i : Axis) : aPlaquette U x i i = 1 := by simp [aPlaquette, ← mul_assoc]

def aEnergy (g : GaugeGroup) (n : Axis → ℕ+) (U : ALinks g n) : ℝ :=
  (∑ p : ASite n × (Axis × Axis), aDefect g (aPlaquette U p.1 p.2.1 p.2.2)) / 2

theorem aEnergy_perm (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis)
    (U : ALinks g n) : aEnergy g (n ∘ e) (aConfigPerm g n e U) = aEnergy g n U := by
  unfold aEnergy
  congr 1
  let E := (aSitePerm n e).prodCongr (e.symm.prodCongr e.symm)
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (aDefect g) (aPlaquette_perm g n e U p.1 p.2.1 p.2.2)

/-- Each unoriented plaquette is counted exactly once in the ordered-pair energy. -/
theorem aEnergy_oriented (g : GaugeGroup) (n : Axis → ℕ+) (U : ALinks g n) :
    aEnergy g n U = ∑ p : ASite n × Directions,
      aDefect g (aPlaquette U p.1 p.2.val.1 p.2.val.2) := by
  classical
  unfold aEnergy
  let f : ASite n × (Axis × Axis) → ℝ :=
    fun p => aDefect g (aPlaquette U p.1 p.2.1 p.2.2)
  let l : ASite n × (Axis × Axis) → ℝ := fun p => if p.2.1 < p.2.2 then f p else 0
  let h : ASite n × (Axis × Axis) → ℝ := fun p => if p.2.2 < p.2.1 then f p else 0
  have split : ∑ p, f p = (∑ p, l p) + ∑ p, h p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ⟨x,i,j⟩ _
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [l,h,hij,not_lt_of_gt hij]
    · subst j; simp [f,l,h,aPlaquette_diag,aDefect_one]
    · simp [l,h,hij,not_lt_of_gt hij]
  have flip : (∑ p, h p) = ∑ p, l p := by
    let s : ASite n × (Axis × Axis) ≃ ASite n × (Axis × Axis) :=
      (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
    rw [← s.sum_comp h]
    apply Finset.sum_congr rfl
    intro ⟨x,i,j⟩ _
    change (if i < j then f (x,j,i) else 0) = (if i < j then f (x,i,j) else 0)
    simp [f,aPlaquette_rev g n U x i j,aDefect_inv]
  have low : (∑ p, l p) = ∑ p : ASite n × Directions,
      aDefect g (aPlaquette U p.1 p.2.val.1 p.2.val.2) := by
    let emb : ASite n × Directions ↪ ASite n × (Axis × Axis) :=
      ⟨fun p => (p.1,p.2.val), fun ⟨x,i⟩ ⟨y,j⟩ eq => by
        have hx := congrArg Prod.fst eq
        have hi := congrArg Prod.snd eq
        exact Prod.ext hx (Subtype.ext hi)⟩
    change (∑ p, l p) = ∑ p : ASite n × Directions, f (emb p)
    rw [← Finset.sum_map Finset.univ emb]
    have hm : ∀ p : ASite n × (Axis × Axis),
        p ∈ Finset.univ.map emb ↔ p.2.1 < p.2.2 := by
      intro ⟨x,i,j⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y,d⟩,eq⟩
        have hd : d.val = (i,j) := congrArg Prod.snd eq
        have hh := d.property
        rw [hd] at hh
        exact hh
      · intro hp
        exact ⟨(x,⟨(i,j),hp⟩),rfl⟩
    calc
      _ = ∑ p ∈ Finset.univ.map emb, l p := by
        symm
        exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun p _ hn => by
          exact if_neg (fun hp => hn ((hm p).2 hp)))
      _ = _ := Finset.sum_congr rfl fun p hp => if_pos ((hm p).1 hp)
  change (∑ p, f p) / 2 = _
  rw [split,flip,low]
  ring

def aPartition (g : GaugeGroup) (n : Axis → ℕ+) (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U : ALinks g n, Real.exp (-β * aEnergy g n U) ∂(Measure.pi fun _ => haar)

theorem aPartition_perm (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis) (β : ℝ)
    (haar : Measure g.image) [SigmaFinite haar] :
    aPartition g (n ∘ e) β haar = aPartition g n β haar := by
  have h : MeasurePreserving (aConfigPerm g n e) (Measure.pi fun _ => haar)
      (Measure.pi fun _ => haar) :=
    measurePreserving_piCongrLeft (fun _ : ASite (n ∘ e) × Axis => haar) (aLinkPerm n e)
  unfold aPartition
  rw [← h.integral_comp' (fun U => Real.exp (-β * aEnergy g (n ∘ e) U))]
  simp only [aEnergy_perm]

theorem aEnergy_public_exact (g : GaugeGroup) (l : ℕ+) (U : Configuration g l) :
    aEnergy g (fun _ => l) U = wilsonEnergy U := by
  rw [aEnergy_oriented]
  rfl

theorem aPartition_public_exact (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) :
    aPartition g (fun _ => l) β haar =
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ => haar) := by
  unfold aPartition
  simp only [aEnergy_public_exact]

theorem aPartition_swap (g : GaugeGroup) (n : Axis → ℕ+) (i : Fin 3) (β : ℝ)
    (haar : Measure g.image) [SigmaFinite haar] :
    aPartition g (n ∘ Equiv.swap i.castSucc (Fin.last 3)) β haar =
      aPartition g n β haar := aPartition_perm g n _ β haar

/-- Unshifted action convention, with the normalized trace in the exponent. -/
def aRawPartition (g : GaugeGroup) (n : Axis → ℕ+) (β : ℝ)
    (haar : Measure g.image) : ℝ :=
  ∫ U : ALinks g n, Real.exp (β * (∑ p : ASite n × Directions,
    (aPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace.re / ((g.n+1 : ℕ) : ℝ)))
    ∂(Measure.pi fun _ => haar)

theorem aRawPartition_shift (g : GaugeGroup) (n : Axis → ℕ+) (β : ℝ)
    (haar : Measure g.image) :
    aRawPartition g n β haar =
      Real.exp (β * Fintype.card (ASite n × Directions)) * aPartition g n β haar := by
  unfold aRawPartition aPartition
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← Real.exp_add, aEnergy_oriented]
  congr 1
  unfold aDefect
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem aRawPartition_perm (g : GaugeGroup) (n : Axis → ℕ+) (e : Equiv.Perm Axis)
    (β : ℝ) (haar : Measure g.image) [SigmaFinite haar] :
    aRawPartition g (n ∘ e) β haar = aRawPartition g n β haar := by
  rw [aRawPartition_shift, aRawPartition_shift, aPartition_perm]
  rw [Fintype.card_congr ((aSitePerm n e).prodCongr (Equiv.refl Directions))]

#print axioms aRawPartition_perm
#print axioms aEnergy_oriented
#print axioms aPartition_public_exact
#print axioms aPartition_swap

#print axioms aPartition_perm
end YangMills.PurityGap
noncomputable section

namespace YangMills.PurityGap

abbrev ASpatial (L : Fin 3 → ℕ+) := (i : Fin 3) → ZMod (L i).val
abbrev ARectSite (L : Fin 3 → ℕ+) (M : ℕ) := ASpatial L × ZMod M
abbrev ARectLinks (G : Type*) (L : Fin 3 → ℕ+) (M : ℕ) := (ARectSite L M × Fin 4) → G
abbrev ASpatialSlices (G : Type*) (L : Fin 3 → ℕ+) (M : ℕ) := ZMod M → (ASpatial L × Fin 3 → G)
abbrev ATemporalSlices (G : Type*) (L : Fin 3 → ℕ+) (M : ℕ) := ZMod M → (ASpatial L → G)

def arRaster (G : Type*) (L : Fin 3 → ℕ+) (M : ℕ) :
    ARectLinks G L M ≃ ASpatialSlices G L M × ATemporalSlices G L M where
  toFun U := (fun t xi => U ((xi.1,t),xi.2.castSucc), fun t x => U ((x,t),Fin.last 3))
  invFun F := fun z => Fin.lastCases (F.2 z.1.2 z.1.1)
    (fun i => F.1 z.1.2 (z.1.1,i)) z.2
  left_inv U := by
    funext z
    obtain ⟨⟨x,t⟩,d⟩ := z
    refine Fin.lastCases ?_ (fun i => ?_) d <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  right_inv F := by
    apply Prod.ext <;> funext t z <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

def arStep {L : Fin 3 → ℕ+} {M : ℕ} (x : ARectSite L M) (d : Fin 4) : ARectSite L M :=
  Fin.lastCases (x.1, x.2+1) (fun i => (x.1 + Pi.single i 1,x.2)) d

def arPlaquette {G : Type*} [Group G] {L : Fin 3 → ℕ+} {M : ℕ}
    (U : ARectLinks G L M) (x : ARectSite L M) (d e : Fin 4) : G :=
  U (x,d) * (U (arStep x d,e) *
    ((U (arStep x e,d))⁻¹ * (U (x,e))⁻¹))

theorem arRibbon_raster {G : Type*} [Group G] {L : Fin 3 → ℕ+} {M : ℕ}
    (F : ASpatialSlices G L M × ATemporalSlices G L M)
    (x : ASpatial L) (t : ZMod M) (i : Fin 3) :
    arPlaquette ((arRaster G L M).symm F) (x,t) i.castSucc (Fin.last 3) =
      F.1 t (x,i) * (F.2 t x * F.1 (t+1) (x,i) *
        (F.2 t (x + Pi.single i 1))⁻¹)⁻¹ := by
  simp only [arPlaquette, arStep, arRaster, Equiv.coe_fn_symm_mk,
    Fin.lastCases_last, Fin.lastCases_castSucc, Prod.fst, Prod.snd, mul_inv_rev, inv_inv, mul_assoc]

theorem arFace_raster {G : Type*} [Group G] {L : Fin 3 → ℕ+} {M : ℕ}
    (F : ASpatialSlices G L M × ATemporalSlices G L M)
    (x : ASpatial L) (t : ZMod M) (i j : Fin 3) :
    arPlaquette ((arRaster G L M).symm F) (x,t) i.castSucc j.castSucc =
      F.1 t (x,i) * (F.1 t (x + Pi.single i 1,j) *
        ((F.1 t (x + Pi.single j 1,i))⁻¹ * (F.1 t (x,j))⁻¹)) := by
  simp only [arPlaquette, arStep, arRaster, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Prod.fst, Prod.snd]

end YangMills.PurityGap

#print axioms YangMills.PurityGap.arRaster
#print axioms YangMills.PurityGap.arRibbon_raster
#print axioms YangMills.PurityGap.arFace_raster

open MeasureTheory Set
open scoped BigOperators
namespace YangMills.PurityGap

variable {G : Type*} [MeasurableSpace G] {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]

theorem arRasterHaar (μ : Measure G) [IsProbabilityMeasure μ] :
    MeasurePreserving (arRaster G L M).symm
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L × Fin 3 => μ).prod
       (Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L => μ))
      (Measure.pi fun _ : ARectSite L M × Fin 4 => μ) := by
  classical
  have hm : Measurable (arRaster G L M).symm := by
    refine measurable_pi_lambda _ ?_
    rintro ⟨⟨x,t⟩,d⟩
    refine Fin.lastCases ?_ (fun i => ?_) d
    · simpa only [arRaster, Equiv.coe_fn_symm_mk,Fin.lastCases_last,Function.comp_def] using
        (measurable_pi_apply x).comp ((measurable_pi_apply t).comp
          (measurable_snd : Measurable (Prod.snd :
            ASpatialSlices G L M × ATemporalSlices G L M → ATemporalSlices G L M)))
    · simpa only [arRaster, Equiv.coe_fn_symm_mk,Fin.lastCases_castSucc,Function.comp_def] using
        (measurable_pi_apply (x,i)).comp ((measurable_pi_apply t).comp
          (measurable_fst : Measurable (Prod.fst :
            ASpatialSlices G L M × ATemporalSlices G L M → ASpatialSlices G L M)))
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have he : (arRaster G L M).symm ⁻¹' (univ.pi S) =
      (univ.pi fun t : ZMod M => univ.pi fun xi : ASpatial L × Fin 3 => S ((xi.1,t),xi.2.castSucc))
        ×ˢ (univ.pi fun t : ZMod M => univ.pi fun x : ASpatial L => S ((x,t),Fin.last 3)) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      constructor
      · intro t xi
        simpa only [arRaster, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] using
          h ((xi.1,t),xi.2.castSucc)
      · intro t x
        simpa only [arRaster, Equiv.coe_fn_symm_mk, Fin.lastCases_last] using
          h ((x,t),Fin.last 3)
    · rintro ⟨ha,hb⟩ ⟨⟨x,t⟩,d⟩
      refine Fin.lastCases ?_ (fun i => ?_) d
      · simpa only [arRaster, Equiv.coe_fn_symm_mk, Fin.lastCases_last] using hb t x
      · simpa only [arRaster, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] using ha t (x,i)
  rw [he, Measure.prod_prod]
  simp only [Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [← Finset.prod_mul_distrib]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.arRasterHaar


noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills.PurityGap

def arEnergy {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]
    (U : ARectLinks g.image L M) : ℝ :=
  ∑ p : ARectSite L M × Directions, aDefect g (arPlaquette U p.1 p.2.val.1 p.2.val.2)

def arPartition (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ)
    [NeZero M] (β : ℝ) (haar : Measure g.image) : ℝ :=
  ∫ U : ARectLinks g.image L M, Real.exp (-β * arEnergy U) ∂(Measure.pi fun _ => haar)

theorem arPartition_raster (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ)
    [NeZero M] (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    arPartition g L M β haar =
      ∫ F : ASpatialSlices g.image L M × ATemporalSlices g.image L M,
        Real.exp (-β * arEnergy ((arRaster g.image L M).symm F))
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L => haar)) := by
  let e : (ASpatialSlices g.image L M × ATemporalSlices g.image L M) ≃ᵐ ARectLinks g.image L M :=
    { toEquiv := (arRaster g.image L M).symm
      measurable_toFun := (arRasterHaar haar).measurable
      measurable_invFun := by
        apply Measurable.prodMk
        · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun xi =>
            measurable_pi_apply ((xi.1,t),xi.2.castSucc)
        · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun x =>
            measurable_pi_apply ((x,t),Fin.last 3) }
  have he : MeasurePreserving e _ _ := arRasterHaar haar
  exact (he.integral_comp' (fun U => Real.exp (-β * arEnergy U))).symm

def arSpatialDefect {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A : ASpatial L × Fin 3 → g.image) (x : ASpatial L) (i j : Fin 3) : ℝ :=
  aDefect g (A (x,i) * (A (x + Pi.single i 1,j) *
    ((A (x + Pi.single j 1,i))⁻¹ * (A (x,j))⁻¹)))

def arSliceEnergy {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A : ASpatial L × Fin 3 → g.image) : ℝ :=
  ∑ x, (arSpatialDefect A x 0 1 + arSpatialDefect A x 0 2 + arSpatialDefect A x 1 2)

def arRibbonEnergy {g : GaugeGroup} {L : Fin 3 → ℕ+}
    (A B : ASpatial L × Fin 3 → g.image) (H : ASpatial L → g.image) : ℝ :=
  ∑ x, ∑ i : Fin 3, aDefect g
    (A (x,i) * (H x * B (x,i) * (H (x + Pi.single i 1))⁻¹)⁻¹)

theorem arEnergy_raster {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]
    (F : ASpatialSlices g.image L M × ATemporalSlices g.image L M) :
    arEnergy ((arRaster g.image L M).symm F) =
      ∑ t : ZMod M, (arSliceEnergy (F.1 t) + arRibbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t)) := by
  classical
  unfold arEnergy
  change (∑ p : ARectSite L M × Directions, aDefect g
    (arPlaquette ((arRaster g.image L M).symm F) p.1 p.2.val.1 p.2.val.2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold arSliceEnergy arRibbonEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (Equiv.ofBijective direction6 direction6_bijective).sum_comp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [direction6]
  have h01 := arFace_raster F x t 0 1
  have h02 := arFace_raster F x t 0 2
  have h12 := arFace_raster F x t 1 2
  have h03 := arRibbon_raster F x t 0
  have h13 := arRibbon_raster F x t 1
  have h23 := arRibbon_raster F x t 2
  change arPlaquette _ (x,t) 0 1 = _ at h01
  change arPlaquette _ (x,t) 0 2 = _ at h02
  change arPlaquette _ (x,t) 1 2 = _ at h12
  change arPlaquette _ (x,t) 0 3 = _ at h03
  change arPlaquette _ (x,t) 1 3 = _ at h13
  change arPlaquette _ (x,t) 2 3 = _ at h23
  rw [h01, h02, h12, h03, h13, h23]
  simp only [arSpatialDefect, add_comm t (1 : ZMod M), add_assoc, add_zero]
  first | rfl | congr 10 <;> first | rfl | apply Subsingleton.elim

theorem arDensity_cycle {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]
    (β : ℝ) (F : ASpatialSlices g.image L M × ATemporalSlices g.image L M) :
    Real.exp (-β * arEnergy ((arRaster g.image L M).symm F)) =
      ∏ t : ZMod M, Real.exp (-β *
        (arSliceEnergy (F.1 t) + arRibbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t))) := by
  rw [arEnergy_raster, ← Real.exp_sum, Finset.mul_sum]

theorem arDensity_balanced_cycle {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ}
    [NeZero M] (β : ℝ)
    (F : ASpatialSlices g.image L M × ATemporalSlices g.image L M) :
    Real.exp (-β * arEnergy ((arRaster g.image L M).symm F)) =
      ∏ t : ZMod M, Real.exp (-β *
        ((arSliceEnergy (F.1 t) + arSliceEnergy (F.1 (t+1))) / 2 +
          arRibbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t))) := by
  rw [arEnergy_raster, ← Real.exp_sum, ← Finset.mul_sum]
  have h : (∑ t : ZMod M, arSliceEnergy (F.1 (t+1))) = ∑ t : ZMod M, arSliceEnergy (F.1 t) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun t => arSliceEnergy (F.1 t))
  congr 1
  simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, h]
  ring

theorem arPartition_balanced_cycle (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ)
    [NeZero M] (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    arPartition g L M β haar =
      ∫ F : ASpatialSlices g.image L M × ATemporalSlices g.image L M,
        ∏ t : ZMod M, Real.exp (-β *
          ((arSliceEnergy (F.1 t) + arSliceEnergy (F.1 (t+1))) / 2 +
            arRibbonEnergy (F.1 t) (F.1 (t+1)) (F.2 t)))
        ∂((Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L × Fin 3 => haar).prod
          (Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L => haar)) := by
  rw [arPartition_raster]
  exact integral_congr_ae (Filter.Eventually.of_forall (arDensity_balanced_cycle β))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.arEnergy_raster
#print axioms YangMills.PurityGap.arDensity_cycle
#print axioms YangMills.PurityGap.arDensity_balanced_cycle

#print axioms YangMills.PurityGap.arPartition_balanced_cycle



noncomputable section
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace YangMills.PurityGap

local instance arPublicGaugeCompact (g : GaugeGroup) : CompactSpace g.image := by
  let n := Fin (g.n + 1)
  have hc : IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_unitary (R := Matrix n n ℂ)) ?_
    apply (Metric.isBounded_closedBall (x := (0 : Matrix n n ℂ)) (r := 1)).subset
    intro U hU
    simpa [Metric.mem_closedBall, dist_zero_right] using entrywise_sup_norm_bound_of_unitary hU
  haveI : CompactSpace (Matrix.unitaryGroup n ℂ) := isCompact_iff_compactSpace.mp hc
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

local instance arPublicGaugeSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  letI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  letI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem arContinuous_defect (g : GaugeGroup) : Continuous (aDefect g) := by
  unfold aDefect Matrix.trace
  fun_prop

theorem arContinuous_slice (g : GaugeGroup) (L : Fin 3 → ℕ+) :
    Continuous (arSliceEnergy (g := g) (L := L)) := by
  have hs (x : ASpatial L) (i j : Fin 3) :
      Continuous (fun A : ASpatial L × Fin 3 → g.image => arSpatialDefect A x i j) := by
    unfold arSpatialDefect
    apply (arContinuous_defect g).comp
    fun_prop
  unfold arSliceEnergy
  exact continuous_finsetSum _ fun x _ => ((hs x 0 1).add (hs x 0 2)).add (hs x 1 2)

theorem arContinuous_ribbon (g : GaugeGroup) (L : Fin 3 → ℕ+) :
    Continuous (fun z : ((ASpatial L × Fin 3 → g.image) ×
      (ASpatial L × Fin 3 → g.image)) × (ASpatial L → g.image) =>
      arRibbonEnergy z.1.1 z.1.2 z.2) := by
  unfold arRibbonEnergy
  apply continuous_finsetSum _
  intro x _
  apply continuous_finsetSum _
  intro i _
  apply (arContinuous_defect g).comp
  fun_prop

def arWeight {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ)
    (A B : ASpatial L × Fin 3 → g.image) (H : ASpatial L → g.image) : ℝ :=
  Real.exp (-β * ((arSliceEnergy A + arSliceEnergy B) / 2 + arRibbonEnergy A B H))

def arKernel {g : GaugeGroup} {L : Fin 3 → ℕ+} (β : ℝ)
    (haar : Measure g.image) (A B : ASpatial L × Fin 3 → g.image) : ℝ :=
  ∫ H : ASpatial L → g.image, arWeight β A B H ∂(Measure.pi fun _ => haar)

theorem arPartition_kernel {g : GaugeGroup} {L : Fin 3 → ℕ+} {M : ℕ} [NeZero M]
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    arPartition g L M β haar =
      ∫ U : ASpatialSlices g.image L M,
        ∏ t : ZMod M, arKernel β haar (U t) (U (t+1))
        ∂(Measure.pi fun _ => Measure.pi fun _ => haar) := by
  rw [arPartition_balanced_cycle]
  let w : ASpatialSlices g.image L M × ATemporalSlices g.image L M → ℝ :=
    fun F => ∏ t : ZMod M, arWeight β (F.1 t) (F.1 (t+1)) (F.2 t)
  have hw : Continuous w := by
    unfold w
    apply continuous_finsetProd _
    intro t _
    unfold arWeight
    have ha := (arContinuous_slice g L).comp
      (show Continuous (fun F : ASpatialSlices g.image L M × ATemporalSlices g.image L M => F.1 t) by fun_prop)
    have hb := (arContinuous_slice g L).comp
      (show Continuous (fun F : ASpatialSlices g.image L M × ATemporalSlices g.image L M => F.1 (t+1)) by fun_prop)
    have hr := (arContinuous_ribbon g L).comp
      (show Continuous (fun F : ASpatialSlices g.image L M × ATemporalSlices g.image L M =>
        ((F.1 t, F.1 (t+1)), F.2 t)) by fun_prop)
    exact Real.continuous_exp.comp (continuous_const.mul (((ha.add hb).div_const 2).add hr))
  letI : Countable (ZMod M) := Finite.to_countable
  letI : Countable (ASpatial L) := Finite.to_countable
  letI : Countable (ASpatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (ASpatial L → g.image) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (ASpatial L × Fin 3 → g.image) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (ASpatialSlices g.image L M) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (ATemporalSlices g.image L M) := Pi.opensMeasurableSpace
  have hi : Integrable w
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L => haar)) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  change (∫ F, w F ∂((Measure.pi fun _ : ZMod M =>
      Measure.pi fun _ : ASpatial L × Fin 3 => haar).prod
      (Measure.pi fun _ : ZMod M => Measure.pi fun _ : ASpatial L => haar))) = _
  rw [integral_prod w hi]
  apply integral_congr_ae
  filter_upwards with U
  unfold w arKernel
  exact integral_fintype_prod_eq_prod
    (fun (t : ZMod M) (H : ASpatial L → g.image) => arWeight β (U t) (U (t+1)) H)

end YangMills.PurityGap
#print axioms YangMills.PurityGap.arContinuous_defect
#print axioms YangMills.PurityGap.arContinuous_slice
#print axioms YangMills.PurityGap.arContinuous_ribbon
#print axioms YangMills.PurityGap.arPartition_kernel
noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

def aExtents (L : Fin 3 → ℕ+) (M : ℕ+) : Axis → ℕ+ :=
  Fin.lastCases M L

def aMergeSite (L : Fin 3 → ℕ+) (M : ℕ+) : ARectSite L M.val ≃ ASite (aExtents L M) where
  toFun x := Fin.lastCases (motive := fun i => ZMod (aExtents L M i).val)
    (cast (by simp only [aExtents, Fin.lastCases_last, Fin.lastCases_castSucc]) x.2)
    (fun i => cast (by simp only [aExtents, Fin.lastCases_last, Fin.lastCases_castSucc]) (x.1 i))
  invFun y := (fun i => cast (by simp only [aExtents, Fin.lastCases_last, Fin.lastCases_castSucc]) (y i.castSucc),
    cast (by simp only [aExtents, Fin.lastCases_last, Fin.lastCases_castSucc]) (y (Fin.last 3)))
  left_inv x := by
    apply Prod.ext
    · funext i; simp only [Fin.lastCases_castSucc, cast_cast, cast_eq]
    · simp only [Fin.lastCases_last, cast_cast, cast_eq]
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc, cast_cast, cast_eq]

private theorem aCastZMod_add_one {a b : ℕ} (h : a = b) (x : ZMod a) :
    cast (congrArg ZMod h) (x + 1) = cast (congrArg ZMod h) x + 1 := by cases h; rfl

theorem aMergeSite_step (L : Fin 3 → ℕ+) (M : ℕ+)
    (x : ARectSite L M.val) (i : Axis) :
    aMergeSite L M (arStep x i) = aStep (aMergeSite L M x) i := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    refine Fin.lastCases ?_ (fun p => ?_) k <;>
    simp only [aMergeSite, arStep, aStep, Equiv.coe_fn_mk, Fin.lastCases_last,
      Fin.lastCases_castSucc, Pi.add_apply]
  · rw [Pi.single_eq_same]
    exact aCastZMod_add_one (by simp only [aExtents, Fin.lastCases_last]) x.2
  · rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last p), add_zero]
  · rw [Pi.single_eq_of_ne (Ne.symm (Fin.castSucc_ne_last j)), add_zero]
  · by_cases eq : p = j
    · subst p
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact aCastZMod_add_one (by simp only [aExtents, Fin.lastCases_castSucc]) (x.1 j)
    · rw [Pi.single_eq_of_ne eq, Pi.single_eq_of_ne (fun h => eq (Fin.castSucc_inj.mp h)),
        add_zero, add_zero]

theorem aPartition_at_rect (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ+)
    (β : ℝ) (haar : Measure g.image) [SigmaFinite haar] :
    aPartition g (aExtents L M) β haar = arPartition g L M.val β haar := by
  let e := (aMergeSite L M).prodCongr (Equiv.refl Axis)
  let F : ALinks g (aExtents L M) ≃ᵐ ARectLinks g.image L M.val :=
    MeasurableEquiv.piCongrLeft (fun _ : ARectSite L M.val × Axis => g.image) e.symm
  have hp : MeasurePreserving F (Measure.pi fun _ => haar) (Measure.pi fun _ => haar) :=
    measurePreserving_piCongrLeft (fun _ : ARectSite L M.val × Axis => haar) e.symm
  have hv (U : ALinks g (aExtents L M)) (x : ARectSite L M.val) (i : Axis) :
      F U (x,i) = U (aMergeSite L M x,i) := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => g.image) U (e (x,i))
    rw [e.symm_apply_apply] at hh
    exact hh
  have hpl (U : ALinks g (aExtents L M)) (x : ARectSite L M.val) (i j : Axis) :
      arPlaquette (F U) x i j = aPlaquette U (aMergeSite L M x) i j := by
    simp only [arPlaquette, aPlaquette, hv, aMergeSite_step]
  have hE (U : ALinks g (aExtents L M)) :
      arEnergy (F U) = aEnergy g (aExtents L M) U := by
    rw [aEnergy_oriented]
    unfold arEnergy
    simp only [hpl]
    exact ((aMergeSite L M).prodCongr (Equiv.refl Directions)).sum_comp
      (fun p => aDefect g (aPlaquette U p.1 p.2.val.1 p.2.val.2))
  unfold aPartition arPartition
  rw [← hp.integral_comp' (fun U => Real.exp (-β * arEnergy U))]
  simp only [hE]

theorem aPartition_cyclic_kernel (g : GaugeGroup) (L : Fin 3 → ℕ+) (M : ℕ+)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    aPartition g (aExtents L M) β haar =
      ∫ U : ASpatialSlices g.image L M.val,
        ∏ t : ZMod M.val, arKernel β haar (U t) (U (t+1))
        ∂(Measure.pi fun _ => Measure.pi fun _ => haar) := by
  rw [aPartition_at_rect]
  exact arPartition_kernel β haar

#print axioms aPartition_at_rect
#print axioms aPartition_cyclic_kernel
end YangMills.PurityGap

