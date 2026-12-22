import NativeSmearTrace
import PurityGapWilsonPhysicalSpaceV4
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Supplemental candidate, not an upstream theorem. Native sequence geometry,
independent gauge functions on all its slices, including the two endpoints. -/
noncomputable section
namespace YangMills.PurityGap.Packet4.MarkedGauge
open MeasureTheory YM YM.Lattice YM.Slice YM.Extraction.Banks
open scoped BigOperators Matrix.Norms.Frobenius InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {G : YM.Gauge} {a : YM.Axis} {n : Side} {m : ℕ}

def leafAct (s : Thread G a n) (A : Leaf G a n) : Leaf G a n := fun p =>
  s p.1 * A p * (s (forward a p.1 p.2))⁻¹

def wireAct (s t u : Thread G a n) : Thread G a n := s * u * t⁻¹

def seqAct (s : Fin (m+2) → Thread G a n) (S : Sequence m G a n) :
    Sequence m G a n :=
  (fun j => leafAct (s j) (S.1 j), fun j => wireAct (s j.castSucc) (s j.succ) (S.2 j))

def gaugeFill (b : Per n) (s : Fin (m+2) → Thread G a n) (x : Site n) : G.El :=
  if h : (x a-b).val < m+2 then s ⟨_,h⟩ (drop a x) else 1

private theorem residue (b : Per n) (i : ℕ) (h : i < n.val) :
    (b+(i:Per n)-b).val = i := by
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

private theorem gaugeFill_at (b : Per n) (hw : m+1 < n.val)
    (s : Fin (m+2) → Thread G a n) (j : Fin (m+2)) (v : Row a n) :
    gaugeFill b s (YM.Slice.plane a (b+(j.val:Per n)) v) = s j v := by
  simp only [gaugeFill, YM.Slice.plane_pos,YM.Slice.dropped, residue b j.val (by omega : j.val < n.val),dif_pos j.isLt]

theorem crop_fill_id (b : Per n) (hw : m+1 < n.val) (S : Sequence m G a n) :
    crop a b m (Time.fill a b S) = S := by
  apply Prod.ext
  · funext j
    simp only [crop,Time.fill,residue b j.val (by omega : j.val < n.val),dif_pos j.isLt]
  · funext j
    simp only [crop,Time.fill,residue b j.val (by omega : j.val < n.val),dif_pos j.isLt]

theorem crop_gauge (b : Per n) (hw : m+1 < n.val) (s : Fin (m+2) → Thread G a n)
    (U : YM.Wilson.Config G n) :
    crop a b m (leaves a (gauge (gaugeFill b s) U)) = seqAct s (crop a b m (leaves a U)) := by
  apply Prod.ext
  · funext j p
    simp [crop,leaves,Lattice.gauge,seqAct,leafAct,gaugeFill_at b hw]
  · funext j v
    change gaugeFill b s (YM.Slice.plane a (b+(j.val:Per n)) v) * _ *
      (gaugeFill b s (YM.Slice.plane a (b+(j.val:Per n)) v + step a))⁻¹ = _
    rw [lift_time]
    have he : b+(j.val:Per n)+1 = b+(j.succ.val:Per n) := by
      simp [Fin.val_succ, Nat.cast_add, add_assoc]
    rw [he]
    change gaugeFill b s (YM.Slice.plane a (b+((j.castSucc.val:ℕ):Per n)) v) * _ *
        (gaugeFill b s (YM.Slice.plane a (b+((j.succ.val:ℕ):Per n)) v))⁻¹ = _
    rw [gaugeFill_at b hw, gaugeFill_at b hw]
    rfl

theorem symbol_of_value (B : Brick a G n) (b : Per n) (hw : B.width < n.val)
    (hinv : GaugeInvariant (B.value b)) (s : Fin (B.joints+2) → Thread G a n)
    (S : Sequence B.joints G a n) : B.symbol (seqAct s S) = B.symbol S := by
  let U := chain a (Time.fill a b S)
  have hc : crop a b B.joints (leaves a U) = S := by
    rw [show leaves a U = Time.fill a b S from (slice a).apply_symm_apply _]
    exact crop_fill_id b hw S
  have hh := hinv (gaugeFill b s) U
  change B.symbol (crop a b B.joints (leaves a (gauge (gaugeFill b s) U))) =
    B.symbol (crop a b B.joints (leaves a U)) at hh
  rwa [crop_gauge b hw s U,hc] at hh

theorem stem_inv (C : Family G) (makes : C.Makes) (N p : ℕ) (Q : Table.PastTest C.book a) :
    GaugeInvariant (stem C Q N p) := by
  intro t U
  unfold stem
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold base
  congr 1
  exact Finset.prod_congr rfl fun i _ => C.invariant makes N p _ _ _ t U

theorem native_symbol (C : Family G) (makes : C.Makes) (N p : ℕ) (Q : Table.PastTest C.book a)
    (B : Brick a G (C.side N p)) (b : Per (C.side N p)) (hw : B.width < (C.side N p).val)
    (he : stem C Q N p = B.value b) :
    ∀ s S, B.symbol (seqAct s S) = B.symbol S := by
  apply symbol_of_value B b hw
  rw [← he]
  exact stem_inv C makes N p Q

#print axioms native_symbol

theorem potential_act (s : Thread G a n) (A : Leaf G a n) :
    potential a (leafAct s A) = potential a A := by
  unfold potential
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : smallLoop a (leafAct s A) f = s f.1 * smallLoop a A f * (s f.1)⁻¹ := by
    simp only [smallLoop,leafAct]
    rw [show forward a (forward a f.1 f.2.val.1) f.2.val.2 =
        forward a (forward a f.1 f.2.val.2) f.2.val.1 from add_right_comm ..]
    group
  rw [h,G.price_conj]

theorem weight_act (s t : Thread G a n) (β : ℝ) (A B : Leaf G a n) (u : Thread G a n) :
    weight a β (leafAct s A) (leafAct t B) (wireAct s t u) = weight a β A B u := by
  have ht : transition a (leafAct s A) (leafAct t B) (wireAct s t u) = transition a A B u := by
    unfold transition
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : connect a (leafAct s A) (leafAct t B) (wireAct s t u) p =
        s p.1 * connect a A B u p * (s p.1)⁻¹ := by
      simp only [connect,leafAct,wireAct,Pi.mul_apply,Pi.inv_apply]
      group
    rw [h,G.price_conj]
  simp only [weight,evenPart,potential_act,ht]

def middleAct (s : Fin (m+2) → Thread G a n) (v : LinksIn m G a n) : LinksIn m G a n :=
  (fun j => leafAct (s j.succ.castSucc) (v.1 j), fun j => wireAct (s j.castSucc) (s j.succ) (v.2 j))

theorem middle_preserve (s : Fin (m+2) → Thread G a n) :
    MeasurePreserving (middleAct s) (middle n a G m) (middle n a G m) := by
  have hL (j : Fin m) : MeasurePreserving (leafAct (s j.succ.castSucc)) (trans n G a) (trans n G a) :=
    measurePreserving_pi _ _ fun p : Tile a n => G.preserve_two_sided _ _
  have hT (j : Fin (m+1)) : MeasurePreserving (wireAct (s j.castSucc) (s j.succ))
      (threads n G a) (threads n G a) :=
    measurePreserving_pi _ _ fun x : Row a n => G.preserve_two_sided _ _
  exact (measurePreserving_pi _ _ hL).prod (measurePreserving_pi _ _ hT)

theorem seed_act (s : Fin (m+2) → Thread G a n)
    (x y : Leaf G a n) (v : LinksIn m G a n) :
    seed (leafAct (s 0) x) (leafAct (s (Fin.last (m+1))) y) (middleAct s v) =
      seqAct s (seed x y v) := by
  refine Prod.ext ?_ rfl
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [seed,TimeKernel.packet,seqAct]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [seed,TimeKernel.packet,seqAct]
  · simp only [seed,TimeKernel.packet,seqAct,middleAct,Fin.snoc_castSucc,Fin.cons_succ]

theorem pulse_act (B : Brick a G n) (β : ℝ)
    (hB : ∀ s S, B.symbol (seqAct s S) = B.symbol S)
    (s : Fin (B.joints+2) → Thread G a n) (x y : Leaf G a n) :
    B.pulse β (leafAct (s 0) x) (leafAct (s (Fin.last (B.joints+1))) y) = B.pulse β x y := by
  let μ := middle n a G B.joints
  let f := fun v : LinksIn B.joints G a n => evaluated β B.symbol
    (seed (leafAct (s 0) x) (leafAct (s (Fin.last (B.joints+1))) y) v)
  have he (v) : f (middleAct s v) = evaluated β B.symbol (seed x y v) := by
    dsimp only [f]; rw [seed_act]
    simp only [evaluated,hB]
    simp only [weightFrame,seqAct,weight_act]
  have h : MeasurePreserving (middleAct s) μ μ := middle_preserve s
  have hfm : AEStronglyMeasurable f μ :=
    (integ_segment β B.symbol B.reads _ _).aestronglyMeasurable
  change (∫ v, f v ∂μ) = _
  calc
    _ = ∫ v, f (middleAct s v) ∂μ := by
      conv_lhs => rw [← h.map_eq]
      exact integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hfm)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall he)

theorem native_pulse (C : Family G) (makes : C.Makes) (N p : ℕ) (Q : Table.PastTest C.book a)
    (B : Brick a G (C.side N p)) (b : Per (C.side N p)) (hw : B.width < (C.side N p).val)
    (he : stem C Q N p = B.value b) (β : ℝ) (s t : Thread G a (C.side N p))
    (x y : Leaf G a (C.side N p)) :
    B.pulse β (leafAct s x) (leafAct t y) = B.pulse β x y := by
  let v : Fin (B.joints+2) → Thread G a (C.side N p) :=
    fun i => if i = 0 then s else if i = Fin.last _ then t else 1
  have hz : Fin.last (B.joints+1) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  simpa [v,hz] using pulse_act B β (native_symbol C makes N p Q B b hw he) v x y

theorem sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [V.HasOrthogonalProjection] (R : E →L[ℂ] E)
    (hR : ∀ x, R x ∈ V) (hRa : ∀ x, R.adjoint x ∈ V) :
    (V.starProjection.comp R).comp V.starProjection = R := by
  have hl : V.starProjection.comp R = R :=
    ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr (hR x)
  have hla : V.starProjection.comp R.adjoint = R.adjoint :=
    ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr (hRa x)
  have hP : V.starProjection.adjoint = V.starProjection := isSelfAdjoint_starProjection V
  rw [hl]
  simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hP] using
    congrArg (fun A : E →L[ℂ] E => A.adjoint) hla

#print axioms native_pulse
#print axioms sandwich

section Row
variable {X J : Type*} [MeasurableSpace X] (μ : Measure X)
    (φ : J → X → X) (hφ : ∀ j, MeasurePreserving (φ j) μ μ)

def pullC (j : J) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (φ j) (hφ j)).toContinuousLinearMap

def fixedC : Submodule ℂ (Lp ℂ 2 μ) := ⨅ j,
  LinearMap.ker (pullC μ φ hφ j - ContinuousLinearMap.id ℂ _).toLinearMap

theorem fixed_iff (f : Lp ℂ 2 μ) :
    f ∈ fixedC μ φ hφ ↔ ∀ j, pullC μ φ hφ j f = f := by
  simp [fixedC, LinearMap.mem_ker, sub_eq_zero]

instance : CompleteSpace (fixedC μ φ hφ) := by
  have h : IsClosed (fixedC μ φ hφ : Set (Lp ℂ 2 μ)) := by
    unfold fixedC
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun j => (pullC μ φ hφ j - ContinuousLinearMap.id ℂ _).isClosed_ker
  exact h.completeSpace_coe

theorem fixed_of_rep (f : Lp ℂ 2 μ) (k : X → ℂ) (hr : (fun x => f x) =ᵐ[μ] k)
    (hi : ∀ j x, k (φ j x) = k x) : f ∈ fixedC μ φ hφ := by
  rw [fixed_iff]
  intro j
  apply Lp.ext
  have hc := (hφ j).quasiMeasurePreserving.ae_eq_comp hr
  have hp := Lp.coeFn_compMeasurePreserving f (hφ j)
  filter_upwards [hp,hc,hr] with x hx hy hz
  change (pullC μ φ hφ j f) x = f (φ j x) at hx
  change f (φ j x) = k (φ j x) at hy
  exact hx.trans (hy.trans ((hi j x).trans hz.symm))

/-- The actual complex cut row equals P R P; no formal adjoint identity, trace,
basis, probability bound or gauge averaging assumption replaces the kernel proof. -/
theorem row_PRP [IsProbabilityMeasure μ] (K : X × X → ℂ) (hK : Measurable K)
    (c : ℝ) (hc : 0 ≤ c) (hb : ∀ z, ‖K z‖ ≤ c)
    (hL : ∀ j x y, K (φ j x,y) = K (x,y))
    (hR : ∀ j x y, K (x,φ j y) = K (x,y)) :
    let P := (fixedC μ φ hφ).starProjection
    let R := cutRowOperator μ K
    (P.comp R).comp P = R := by
  dsimp only
  let V := fixedC μ φ hφ
  let R := cutRowOperator μ K
  have rr (f : Lp ℂ 2 μ) : (fun x => (R f) x) =ᵐ[μ] markedComplexRow μ K f := by
    have hh := markedComplexKernelOp_rep μ K hK c hc hb
    dsimp [R]
    rw [cutRowOperator_unique μ K _ hh]
    exact hh f
  have lef (f : Lp ℂ 2 μ) : R f ∈ V := by
    apply fixed_of_rep μ φ hφ _ _ (rr f)
    intro j x
    simp only [markedComplexRow,hL]
  have kill (f : Lp ℂ 2 μ) (hf : f ∈ Vᗮ) : R f = 0 := by
    apply Lp.ext
    filter_upwards [rr f, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx h0
    rw [hx,h0]
    change markedComplexRow μ K f x = 0
    let k := fun y => star (K (x,y))
    have hm : MemLp k 2 μ := MemLp.of_bound
      (continuous_star.comp_aestronglyMeasurable (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) c
      (Filter.Eventually.of_forall fun y => by simpa [k] using hb (x,y))
    let g := hm.toLp k
    have hg : g ∈ V := fixed_of_rep μ φ hφ g k hm.coeFn_toLp (fun j y => by simp [k,hR])
    have hi : ⟪g,f⟫_ℂ = 0 := (V.mem_orthogonal f).mp hf g hg
    rw [← hi, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with y hy
    change K (x,y) * f y = f y * star ((hm.toLp k) y)
    rw [hy]
    simp [k,mul_comm]
  apply ContinuousLinearMap.ext
  intro f
  change V.starProjection (R (V.starProjection f)) = R f
  rw [Submodule.starProjection_eq_self_iff.mpr (lef _)]
  have he := kill _ (Submodule.sub_starProjection_mem_orthogonal (K := V) f)
  rwa [map_sub,sub_eq_zero,eq_comm] at he

end Row
#print axioms row_PRP


theorem publicAct {g : GaugeGroup} (a : YM.Axis) (n : Side) (s : Spatial n.val → g.image)
    (x : WilsonSlice g n.val) :
    (leafPublic g a n).symm (temporalTranslate s x) =
    leafAct ((threadPublic g a n).symm s) ((leafPublic g a n).symm x) := by
  funext p
  rcases p with ⟨v,d⟩
  obtain ⟨i,rfl⟩ := (transverse a).surjective d
  simp only [leafAct, leafPublic_inv_apply,threadPublic_inv_apply,rowIndex_forward,temporalTranslate]

@[simp] theorem leaf_one (x : Leaf G a n) : leafAct 1 x = x := by
  funext p; simp [leafAct]

def publicPulse {g : GaugeGroup} (a : YM.Axis) (n : Side)
    (B : Brick a g.core n) (β : ℝ) (z : WilsonSlice g n.val × WilsonSlice g n.val) :=
  B.pulse β ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2)

private theorem publicPres (g : GaugeGroup) (n : Side) (s : Spatial n.val → g.image) :
    MeasurePreserving (temporalTranslate s) (wilsonSpatialHaar g.core.probHaar)
      (wilsonSpatialHaar g.core.probHaar) := by
  letI : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
    inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
  letI hl : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
    inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El _ _ g.core.probHaar)
  letI hr : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
    inferInstanceAs (@Measure.IsMulRightInvariant g.core.El _ _ g.core.probHaar)
  exact @measurePreserving_wilsonGauge g n.val _ g.core.probHaar _ hl hr s

def gaussP (g : GaugeGroup) (n : Side) :=
  (fixedC (wilsonSpatialHaar g.core.probHaar) temporalTranslate (publicPres g n)).starProjection

theorem native_PRP {g : GaugeGroup} (C : Family g.core) (makes : C.Makes) (N p : ℕ)
    (Q : Table.PastTest C.book a) (B : Brick a g.core (C.side N p))
    (b : Per (C.side N p)) (hw : B.width < (C.side N p).val) (he : stem C Q N p = B.value b)
    (β : ℝ) :
    let n := C.side N p
    let P := gaussP g n
    let R := cutRowOperator (wilsonSpatialHaar g.core.probHaar) (publicPulse a n B β)
    (P.comp R).comp P = R := by
  dsimp only
  let n := C.side N p
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
    inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
  letI : IsProbabilityMeasure (wilsonSpatialHaar (L := n.val) g.core.probHaar) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let K := publicPulse a n B β
  have hc : Continuous K := (testB_cont β B.symbol B.reads).comp
    (((continuous_leafPublic_inv g a n).comp continuous_fst).prodMk
      ((continuous_leafPublic_inv g a n).comp continuous_snd))
  obtain ⟨c,hc0,hb⟩ := markedCompactNormBound K hc
  change ((gaussP g n).comp (cutRowOperator _ K)).comp _ = _
  apply row_PRP _ _ (publicPres g n) K hc.measurable c hc0 hb
  · intro j x y
    dsimp only [K,publicPulse]
    rw [publicAct]
    simpa only [leaf_one] using native_pulse C makes N p Q B b hw he β
      ((threadPublic g a n).symm j) 1 ((leafPublic g a n).symm x) ((leafPublic g a n).symm y)
  · intro j x y
    dsimp only [K,publicPulse]
    rw [publicAct]
    simpa only [leaf_one] using native_pulse C makes N p Q B b hw he β
      1 ((threadPublic g a n).symm j) ((leafPublic g a n).symm x) ((leafPublic g a n).symm y)

#print axioms native_PRP
end YangMills.PurityGap.Packet4.MarkedGauge
