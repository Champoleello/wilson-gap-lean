import GaussPhysicalDiagonal
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

section Kernel
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [SecondCountableTopology X] [FirstCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def tapeKernel {q : ℕ} (K : Fin (q+1) → YM.TimeKernel.K X) (z : X × X) : ℂ :=
  ∫ u : Fin q → X, YM.TimeKernel.segment K (YM.TimeKernel.packet u z.1 z.2)
    ∂(Measure.pi fun _ => μ)

theorem tapeIntegrand_cont {q : ℕ} (K : Fin (q+1) → YM.TimeKernel.K X)
    (hK : ∀ i, Continuous (uncurry (K i))) :
    Continuous (fun z : (X × X) × (Fin q → X) =>
      YM.TimeKernel.segment K (YM.TimeKernel.packet z.2 z.1.1 z.1.2)) := by
  have hp (i : Fin (q+2)) :
      Continuous (fun z : (X × X) × (Fin q → X) => YM.TimeKernel.packet z.2 z.1.1 z.1.2 i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [YM.TimeKernel.packet]; fun_prop
    simp only [YM.TimeKernel.packet,Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp; fun_prop
    · simp; fun_prop
  unfold YM.TimeKernel.segment
  exact continuous_finsetProd _ fun i _ => (hK i).comp ((hp i.castSucc).prodMk (hp i.succ))

theorem tape_cont {q : ℕ} (K : Fin (q+1) → YM.TimeKernel.K X)
    (hK : ∀ i, Continuous (uncurry (K i))) : Continuous (tapeKernel μ K) :=
  markedCompactIntegralContinuous (Measure.pi fun _ : Fin q => μ) _ (tapeIntegrand_cont K hK)

theorem conv_cont (K J : X × X → ℂ) (hK : Continuous K) (hJ : Continuous J) :
    Continuous (markedConvolution μ K J) :=
  markedCompactIntegralContinuous μ (fun z : (X × X) × X => K (z.1.1,z.2) * J (z.2,z.1.2))
    ((hK.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hJ.comp (continuous_snd.prodMk continuous_fst.snd)))

theorem tape_zero (K : Fin 1 → YM.TimeKernel.K X) : tapeKernel μ K = uncurry (K 0) := by
  funext z
  unfold tapeKernel
  have h (u : Fin 0 → X) :
      YM.TimeKernel.segment K (YM.TimeKernel.packet u z.1 z.2) = K 0 z.1 z.2 := by
    simp [YM.TimeKernel.segment,YM.TimeKernel.packet]
    rfl
  simp_rw [h]
  simp [uncurry]

theorem tape_step {q : ℕ} (K : Fin (q+2) → YM.TimeKernel.K X)
    (hK : ∀ i, Continuous (uncurry (K i))) :
    tapeKernel μ K = markedConvolution μ (uncurry (K 0)) (tapeKernel μ (Fin.tail K)) := by
  funext z
  let G := fun u : Fin (q+1) → X => YM.TimeKernel.segment K (YM.TimeKernel.packet u z.1 z.2)
  change (∫ u, G u ∂(Measure.pi fun _ => μ)) = _
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (q+1) => μ) 0).symm).integral_comp']
  have he (v : X × (Fin q → X)) :
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => X) 0).symm v) =
      K 0 z.1 v.1 * YM.TimeKernel.segment (Fin.tail K) (YM.TimeKernel.packet v.2 v.1 z.2) := by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,G,YM.TimeKernel.cut_head,cast_eq]
  simp_rw [he]
  have hi : Integrable (fun v : X × (Fin q → X) =>
      K 0 z.1 v.1 * YM.TimeKernel.segment (Fin.tail K) (YM.TimeKernel.packet v.2 v.1 z.2))
      (μ.prod (Measure.pi fun _ : Fin q => μ)) := by
    apply cutIntegrable
    exact ((hK 0).comp (continuous_const.prodMk continuous_fst)).mul
      ((tapeIntegrand_cont (Fin.tail K) (fun i => hK i.succ)).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  rw [integral_prod _ hi]
  unfold markedConvolution tapeKernel
  simp_rw [integral_const_mul,uncurry]

theorem row_comp (K J : X × X → ℂ) (hK : Continuous K) (hJ : Continuous J) :
    cutRowOperator μ (markedConvolution μ K J) = (cutRowOperator μ K) * (cutRowOperator μ J) := by
  obtain ⟨c,hc,hkc⟩ := markedCompactNormBound K hK
  obtain ⟨d,hd,hjd⟩ := markedCompactNormBound J hJ
  rw [cutRowOperator_unique μ K _ (markedComplexKernelOp_rep μ K hK.measurable c hc hkc),
    cutRowOperator_unique μ J _ (markedComplexKernelOp_rep μ J hJ.measurable d hd hjd)]
  apply cutRowOperator_unique
  intro f
  simp only [mul_apply_eq_comp]
  rw [markedKernelComposition_actual μ K J hK.measurable hJ.measurable c d hc hd hkc hjd f]
  exact markedComplexKernelOp_rep μ _ _ _ _ _ f

theorem tape_row {q : ℕ} (K : Fin (q+1) → YM.TimeKernel.K X)
    (hK : ∀ i, Continuous (uncurry (K i))) :
    cutRowOperator μ (tapeKernel μ K) =
      (List.ofFn (fun i => cutRowOperator μ (uncurry (K i)))).prod := by
  induction q with
  | zero => rw [tape_zero]; simp [List.ofFn_succ]
  | succ q ih =>
    rw [tape_step μ K hK,row_comp μ (uncurry (K 0)) (tapeKernel μ (Fin.tail K)) (hK 0)
      (tape_cont μ (Fin.tail K) (fun i => hK i.succ)),
      ih (Fin.tail K) (fun i => hK i.succ)]
    conv_rhs => rw [List.ofFn_succ,List.prod_cons]
    rfl

end Kernel
#print axioms tape_step
#print axioms tape_row

section Geometry
variable {q : ℕ}
local notation "M" => q+3

private def tick (c : ZMod M) (i : ℕ) := c + 2 + (i : ZMod M)
private theorem tick_shift (c : ZMod M) (i : ℕ) : tick c (i+1) = tick c i + 1 := by
  simp [tick,Nat.cast_add,add_assoc]

private theorem tick_residue (c : ZMod M) (i : ℕ) (hi : i < M) :
    (tick c i - (c+2)).val = i := by
  rw [tick,add_sub_cancel_left,ZMod.val_natCast_of_lt hi]

private theorem tick_unique (c : ZMod M) {i j : ℕ} (hi : i < M) (hj : j < M)
    (h : tick c i = tick c j) : i = j := by
  rw [← tick_residue c i hi,h,tick_residue c j hj]

private theorem tick_residue_inv (c t : ZMod M) :
    tick c ((t-(c+2)).val) = t := by simp [tick,ZMod.natCast_zmod_val]

private theorem tick_init (c : ZMod M) : tick c 0 = c+1+1 := by
  simp [tick, one_add_one_eq_two, add_assoc]

private theorem tick_end (c : ZMod M) : tick c (q+1) = c := by
  have h : (2 : ZMod M) + ((q+1 : ℕ) : ZMod M) = 0 := by
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,← Nat.cast_add,
      show 2+(q+1) = M by omega,ZMod.natCast_self]
  rw [tick,add_assoc,h,add_zero]

private theorem tick_removed (c : ZMod M) : tick c (q+2) = c+1 := by
  rw [show q+2 = (q+1)+1 by omega,tick_shift,tick_end]

private theorem tick_ne_removed (c : ZMod M) {i : ℕ} (hi : i < q+2) :
    tick c i ≠ c+1 := by
  intro he
  have h := tick_unique c (by omega : i < M) (by omega : q+2 < M) (he.trans (tick_removed c).symm)
  omega

private theorem residue_ne (c t : ZMod M) {i : ℕ} (h : t ≠ tick c i) :
    (t-(c+2)).val ≠ i := by
  intro he
  exact h ((tick_residue_inv c t).symm.trans (congrArg (tick c) he))

private def inAt (c : ZMod M) (j : Fin q) : cutSites c :=
  ⟨tick c (j.val+1),tick_ne_removed c (by omega)⟩

private def middleAt (c : ZMod M) (j : Fin q) :
    markedInterior (cutLast c (by omega)) (cutFirst c (by omega)) :=
  ⟨⟨inAt c j, by
    intro he
    have hh := congrArg (fun z : cutSites c => z.val) he
    change tick c (j.val+1) = c+1+1 at hh
    have ht := tick_unique c (by omega : j.val+1 < M) (by omega : 0 < M) (hh.trans (tick_init c).symm)
    omega⟩, by
    intro he
    have hh := congrArg (fun z : {t : cutSites c // t ≠ cutLast c (by omega)} => z.val.val) he
    change tick c (j.val+1) = c at hh
    have ht := tick_unique c (by omega : j.val+1 < M) (by omega : q+1 < M) (hh.trans (tick_end c).symm)
    omega⟩

private theorem mid_index_bijective (c : ZMod M) : Function.Bijective (middleAt c) := by
  constructor
  · intro j k h
    apply Fin.ext
    have hh := congrArg (fun z : markedInterior (cutLast c (by omega)) (cutFirst c (by omega)) =>
      z.val.val.val) h
    change tick c (j.val+1) = tick c (k.val+1) at hh
    have := tick_unique c (by omega : j.val+1 < M) (by omega : k.val+1 < M) hh
    omega
  · intro t
    let d := (t.val.val.val-(c+2)).val
    have hlt : d < M := ZMod.val_lt _
    have h0 : d ≠ 0 := residue_ne c _ (by
      intro h; apply t.val.prop; apply Subtype.ext
      exact h.trans (tick_init c))
    have h1 : d ≠ q+1 := residue_ne c _ (by
      intro h; apply t.prop; apply Subtype.ext; apply Subtype.ext
      exact h.trans (tick_end c))
    have h2 : d ≠ q+2 := residue_ne c _ (by
      intro h; exact t.val.val.prop (h.trans (tick_removed c)))
    refine ⟨⟨d-1,by omega⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change tick c (d-1+1) = t.val.val.val
    rw [show d-1+1 = d by omega]
    exact tick_residue_inv c _

private def edgeAt (c : ZMod M) (j : Fin (q+1)) : ZMod M := tick c j.val

private theorem edge_mem (c : ZMod M) (j : Fin (q+1)) :
    edgeAt c j ∈ (Finset.univ.erase c).erase (c+1) := by
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  refine ⟨tick_ne_removed c (by omega),?_⟩
  intro h
  have := tick_unique c (by omega : j.val < M) (by omega : q+1 < M) (h.trans (tick_end c).symm)
  omega

private theorem edge_surj (c t : ZMod M) (ht : t ∈ (Finset.univ.erase c).erase (c+1)) :
    ∃ j : Fin (q+1), edgeAt c j = t := by
  have hs : t ≠ c+1 ∧ t ≠ c := by simpa only [Finset.mem_erase,Finset.mem_univ,and_true] using ht
  let d := (t-(c+2)).val
  have hlt : d < M := ZMod.val_lt _
  have h1 : d ≠ q+1 := residue_ne c t (fun h => hs.2 (h.trans (tick_end c)))
  have h2 : d ≠ q+2 := residue_ne c t (fun h => hs.1 (h.trans (tick_removed c)))
  exact ⟨⟨d,by omega⟩,tick_residue_inv c _⟩



private def midEquiv (c : ZMod M) :
    Fin q ≃ markedInterior (cutLast c (by omega)) (cutFirst c (by omega)) :=
  Equiv.ofBijective (middleAt c) (mid_index_bijective c)

private theorem restore_tape {X : Type*} [MeasurableSpace X] (c : ZMod M)
    (x y filler : X) (v : Fin q → X)
    (i : Fin (q+2)) :
    let V := MeasurableEquiv.piCongrLeft (fun _ : markedInterior
      (cutLast c (by omega)) (cutFirst c (by omega)) => X) (midEquiv c)
    restoreMarkedSlice (c+1)
      (restoreMarkedEndpoints (cutLast c (by omega)) (cutFirst c (by omega)) (V v) x y)
      filler (tick c i.val) = YM.TimeKernel.packet v x y i := by
  let V := MeasurableEquiv.piCongrLeft (fun _ : markedInterior
      (cutLast c (by omega)) (cutFirst c (by omega)) => X) (midEquiv c)
  dsimp only
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hh := (markedAtLeastThreeEndpoints (show 3 ≤ M by omega) c).1.symm
    have hg := (markedAtLeastThreeEndpoints (show 3 ≤ M by omega) c).2.1
    have hd := (markedAtLeastThreeEndpoints (show 3 ≤ M by omega) c).2.2
    simp only [Fin.val_last,tick_end,YM.TimeKernel.packet,Fin.snoc_last,restoreMarkedSlice,dif_pos hh,
      restoreMarkedEndpoints]
    rw [dif_pos (fun h => hg (congrArg Subtype.val h).symm)]
    have he : (⟨⟨c,hh⟩,_⟩ : {t : cutSites c // t ≠ cutLast c (by omega)}) =
        cutFirst c (by omega) := rfl
    simp [restoreMarkedSlice,he]
  refine Fin.cases ?_ (fun j => ?_) j
  · have hne := (markedAtLeastThreeEndpoints (show 3 ≤ M by omega) c).2.2
    simp only [Fin.val_castSucc,Fin.val_zero,tick_init,YM.TimeKernel.packet,Fin.snoc_castSucc,
      Fin.cons_zero,restoreMarkedSlice,dif_pos hne,restoreMarkedEndpoints]
    simp [restoreMarkedSlice,cutLast]
  · have hh : tick c (j.val+1) ≠ c+1 := tick_ne_removed c (by omega)
    simp only [Fin.val_castSucc,Fin.val_succ,YM.TimeKernel.packet,Fin.snoc_castSucc,Fin.cons_succ,
      restoreMarkedSlice,dif_pos hh,restoreMarkedEndpoints]
    have h1 := (middleAt c j).val.prop
    have h2 := (middleAt c j).prop
    change (⟨tick c (j.val+1),hh⟩ : cutSites c) ≠ cutLast c (by omega) at h1
    rw [dif_pos h1]
    change (⟨⟨tick c (j.val+1),hh⟩,h1⟩ : {t : cutSites c // t ≠ cutLast c (by omega)}) ≠
      cutFirst c (by omega) at h2
    rw [dif_pos h2]
    change V v (midEquiv c j) = v j
    simp [V,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem rest_tape (K : ZMod M → YM.TimeKernel.K X) (c : ZMod M) (y : X) :
    restRibbonKernel μ K c (by omega) y = tapeKernel μ (fun i : Fin (q+1) => K (edgeAt c i)) := by
  classical
  funext z
  let E := MeasurableEquiv.piCongrLeft (fun _ : markedInterior
      (cutLast c (by omega)) (cutFirst c (by omega)) => X) (midEquiv c)
  let A := fun v : markedInterior (cutLast c (by omega)) (cutFirst c (by omega)) → X =>
    restRibbonPath K c y (restoreMarkedEndpoints (cutLast c (by omega)) (cutFirst c (by omega)) v z.1 z.2)
  have he := measurePreserving_piCongrLeft
    (fun _ : markedInterior (cutLast c (by omega)) (cutFirst c (by omega)) => μ) (midEquiv c)
  change (∫ v, A v ∂(Measure.pi fun _ => μ)) = _
  rw [← he.integral_comp' A]
  apply integral_congr_ae
  filter_upwards with v
  let u := restoreMarkedSlice (c+1)
    (restoreMarkedEndpoints (cutLast c (by omega)) (cutFirst c (by omega)) (E v) z.1 z.2) y
  change (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (u t) (u (t+1))) =
    ∏ j : Fin (q+1), K (edgeAt c j)
      (YM.TimeKernel.packet v z.1 z.2 j.castSucc) (YM.TimeKernel.packet v z.1 z.2 j.succ)
  symm
  refine Finset.prod_bij (fun i _ => edgeAt c i) (fun i _ => edge_mem c i) ?_ ?_ ?_
  · intro j _ k _ h
    exact Fin.ext (tick_unique c (by omega) (by omega) h)
  · intro t ht
    obtain ⟨j,hj⟩ := edge_surj c t ht
    exact ⟨j,Finset.mem_univ _,hj⟩
  · intro j _
    have h1 := (restore_tape c z.1 z.2 y v j.castSucc).symm
    have h2 := (restore_tape c z.1 z.2 y v j.succ).symm
    change YM.TimeKernel.packet v z.1 z.2 j.castSucc = u (edgeAt c j) at h1
    change YM.TimeKernel.packet v z.1 z.2 j.succ = u (tick c (j.val+1)) at h2
    rw [h1,h2,tick_shift]
    rfl
end Geometry

#print axioms rest_tape

section ListCut
variable {α : Type*}

private theorem finEquiv_val {N : ℕ} [NeZero N] (x : ZMod N) :
    ((ZMod.finEquiv N).symm x).val = x.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

/-- The suffix after the two edges precedes, not follows, the prefix before them. -/
theorem read_after_cut (a b : List α) (u v : α) (N : ℕ) [NeZero N]
    (hN : (a ++ [u,v] ++ b).length = N)
    (i : Fin (b ++ a).length) :
    (a ++ [u,v] ++ b).get (Fin.cast hN.symm
      ((ZMod.finEquiv N).symm ((a.length : ZMod N)+2+(i.val : ZMod N)))) =
    (b ++ a).get i := by
  let A := a ++ [u,v] ++ b
  let j := Fin.cast hN.symm ((ZMod.finEquiv N).symm ((a.length : ZMod N)+2+(i.val : ZMod N)))
  change A.get j = _
  have hn : a.length+2+b.length = N := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hN
    omega
  have hi := i.isLt
  simp only [List.length_append] at hi
  by_cases hb : i.val < b.length
  · have hh : j.val = a.length+2+i.val := by
      change ((ZMod.finEquiv N).symm _).val = _
      rw [finEquiv_val, show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num,
        ← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
    have hj : j = ⟨a.length+2+i.val,by simp [A]; omega⟩ := Fin.ext hh
    rw [hj]
    simp only [A,List.get_eq_getElem,Fin.val_mk]
    rw [List.getElem_append_right (as := a++[u,v]) (by simp),List.getElem_append_left hb]
    simp
  · have hh : (a.length : ZMod N)+2+(i.val : ZMod N) = ((i.val-b.length : ℕ) : ZMod N) := by
      rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ← Nat.cast_add, ← Nat.cast_add,
        show a.length+2+i.val = N+(i.val-b.length) by omega, Nat.cast_add,ZMod.natCast_self,zero_add]
    have hh' : j.val = i.val-b.length := by
      change ((ZMod.finEquiv N).symm _).val = _
      rw [finEquiv_val, hh,ZMod.val_natCast_of_lt (by omega)]
    have hj : j = ⟨i.val-b.length,by simp [A]; omega⟩ := Fin.ext hh'
    rw [hj]
    simp only [A,List.get_eq_getElem,Fin.val_mk]
    have hsmall : i.val-b.length < a.length := by omega
    rw [List.getElem_append_right (as := b) (by omega),
      List.getElem_append_left (as := a++[u,v]) (by simp; omega),List.getElem_append_left hsmall]

end ListCut

section RowCut
variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [FirstCountableTopology Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (e : X ≃ᵐ Y)

def rowOf (K : YM.TimeKernel.K X) := cutRowOperator μ (fun z : Y × Y => K (e.symm z.1) (e.symm z.2))

private def listed {N : ℕ} [NeZero N] (w : List (YM.TimeKernel.K X)) (hw : w.length = N)
    (t : ZMod N) (x y : Y) : ℂ :=
  w.get (Fin.cast hw.symm ((ZMod.finEquiv N).symm t)) (e.symm x) (e.symm y)

theorem orderedCutN (a b : List (YM.TimeKernel.K X)) (u v : YM.TimeKernel.K X)
    (N : ℕ) [NeZero N] (hw : (a ++ [u,v] ++ b).length = N)
    (hN : 3 ≤ N) (y : Y)
    (hc : ∀ t ∈ b++a, Continuous (fun z : Y × Y => t (e.symm z.1) (e.symm z.2))) :
    cutRowOperator μ (restRibbonKernel μ (listed e (a ++ [u,v] ++ b) hw) (a.length : ZMod N) hN y) =
      ((b++a).map (rowOf μ e)).prod := by
  obtain ⟨q,rfl⟩ : ∃ q, N = q+3 := ⟨N-3,by omega⟩
  let c : ZMod (q+3) := a.length
  have hlen : (b++a).length = q+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw ⊢
    omega
  let G := fun i : Fin (q+1) => (b++a).get (Fin.cast hlen.symm i)
  have he (i : Fin (q+1)) :
      listed e (a ++ [u,v] ++ b) hw (edgeAt c i) = fun x y => G i (e.symm x) (e.symm y) := by
    funext x y
    have hh := read_after_cut a b u v (q+3) hw (Fin.cast hlen.symm i)
    change (a ++ [u,v] ++ b).get (Fin.cast hw.symm ((ZMod.finEquiv (q+3)).symm (edgeAt c i)))
      (e.symm x) (e.symm y) = G i (e.symm x) (e.symm y)
    exact congrFun (congrFun hh (e.symm x)) (e.symm y)
  have hc' (i : Fin (q+1)) : Continuous (uncurry fun x y => G i (e.symm x) (e.symm y)) :=
    hc _ (List.get_mem ..)
  rw [rest_tape μ (listed e (a ++ [u,v] ++ b) hw) c y]
  simp_rw [he]
  rw [tape_row μ _ hc']
  have hh : List.ofFn G = b++a :=
    (List.ofFn_congr hlen (List.get (b++a))).symm.trans (List.ofFn_get _)
  rw [← hh,List.map_ofFn]
  rfl

theorem orderedCut (a b : List (YM.TimeKernel.K X)) (u v : YM.TimeKernel.K X)
    [NeZero (a ++ [u,v] ++ b).length]
    (hN : 3 ≤ (a ++ [u,v] ++ b).length) (y : Y)
    (hc : ∀ t ∈ b++a, Continuous (fun z : Y × Y => t (e.symm z.1) (e.symm z.2))) :
    cutRowOperator μ (restRibbonKernel μ (compressedFamily e (a ++ [u,v] ++ b))
      (a.length : ZMod (a ++ [u,v] ++ b).length) hN y) =
      ((b++a).map (rowOf μ e)).prod :=
  orderedCutN μ e a b u v _ rfl hN y hc

end RowCut
#print axioms orderedCut

section PhysicalWord
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [CompleteSpace V]

theorem compress_adjoint (A : E →L[ℂ] E) :
    compress V A.adjoint = (compress V A).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  have hleft (a : E) (x : V) :
      ⟪V.orthogonalProjectionOnto a,x⟫_ℂ = ⟪a,(x : E)⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
  have hright (x : V) (a : E) :
      ⟪x,V.orthogonalProjectionOnto a⟫_ℂ = ⟪(x : E),a⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  change ⟪V.orthogonalProjectionOnto (A.adjoint (u : E)),v⟫_ℂ =
    ⟪u,V.orthogonalProjectionOnto (A (v : E))⟫_ℂ
  rw [hleft,hright,ContinuousLinearMap.adjoint_inner_left]

theorem compress_word (F T H : E →L[ℂ] E)
    (hf : ∀ x : V, F x ∈ V) (ht : ∀ x : V, T x ∈ V) (hh : ∀ x : V, H x ∈ V)
    (k r : ℕ) :
    compress V (F * T^k * H * T^r) = compress V F * (compress V T)^k * compress V H * (compress V T)^r := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change V.starProjection ((F*T^k*H*T^r) x) = _
  rw [word_on_physical V F T H hf ht hh]
  apply V.starProjection_eq_self_iff.mpr
  simpa only [← word_on_physical V F T H hf ht hh] using
    ((compress V F * (compress V T)^k * compress V H * (compress V T)^r) x).prop

end PhysicalWord

section NativeOperators
open YM.Lattice YM.Extraction.Banks
open scoped Matrix.Norms.Frobenius
local instance nativeProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance nativeLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance nativeRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)

variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar

def slabC (B : YM.Slice.Brick a g.core n) (β : ℝ) :=
  cutRowOperator μn (publicPulse a n B β)
def slabG (B : YM.Slice.Brick a g.core n) (β : ℝ) := compress Vn (slabC B β)

theorem pulse_cont (B : YM.Slice.Brick a g.core n) (β : ℝ) : Continuous (publicPulse a n B β) :=
  (YM.Slice.testB_cont β B.symbol B.reads).comp
    (((continuous_leafPublic_inv g a n).comp continuous_fst).prodMk
      ((continuous_leafPublic_inv g a n).comp continuous_snd))

theorem slabFlip (B : YM.Slice.Brick a g.core n) (β : ℝ) :
    rowOf μn (leafPublic g a n) (YM.TimeKernel.op (B.pulse β)) = (slabC B β).adjoint := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μn :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let K := publicPulse a n B β
  let J := fun z : WilsonSlice g n.val × WilsonSlice g n.val => star (K z.swap)
  have hc : Continuous K := pulse_cont B β
  have hj : Continuous J := (hc.comp continuous_swap).star
  obtain ⟨d,hd,hkd⟩ := markedCompactNormBound K hc
  have hjd (z) : ‖J z‖ ≤ d := by simpa [J] using hkd z.swap
  change cutRowOperator μn J = (cutRowOperator μn K).adjoint
  rw [cutRowOperator_unique μn J _ (markedComplexKernelOp_rep μn J hj.measurable d hd hjd),
    cutRowOperator_unique μn K _ (markedComplexKernelOp_rep μn K hc.measurable d hd hkd)]
  exact markedSlabAdjoint_of_flip μn K J hc.measurable hj.measurable d hd hkd hjd (fun _ => rfl)

theorem cleanRow (β : ℝ) :
    rowOf μn (leafPublic g a n) (YM.Slice.heat a β) = cleanTransfer (L := n.val) g.core.probHaar β := by
  unfold rowOf cleanTransfer
  congr 1
  funext z
  exact heat_public g a n β z.1 z.2

theorem slab_support (C : YM.Family g.core) (N p : ℕ) (Q : YM.Table.PastTest C.book a)
    (makes : C.Makes) (B : YM.Slice.Brick a g.core (C.side N p))
    (b : Per (C.side N p)) (hw : B.width < (C.side N p).val) (he : stem C Q N p = B.value b)
    (β : ℝ) :
    let V := gaugeSector (L := (C.side N p).val) g.core.probHaar
    (∀ x, slabC B β x ∈ V) ∧ (∀ x, (slabC B β).adjoint x ∈ V) := by
  dsimp only
  let V := gaugeSector (L := (C.side N p).val) g.core.probHaar
  have h : (V.starProjection.comp (slabC B β)).comp V.starProjection = slabC B β :=
    native_PRP C makes N p Q B b hw he β
  have hP : V.starProjection.adjoint = V.starProjection := isSelfAdjoint_starProjection V
  have hA := congrArg (fun T : Lp ℂ 2 (wilsonSpatialHaar (L := (C.side N p).val) g.core.probHaar) →L[ℂ]
      Lp ℂ 2 (wilsonSpatialHaar (L := (C.side N p).val) g.core.probHaar) => T.adjoint) h
  have hh : (V.starProjection.comp (slabC B β).adjoint).comp V.starProjection = (slabC B β).adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp,hP,ContinuousLinearMap.comp_assoc] using hA
  exact ⟨(supported_of_PRP g.core.probHaar _ h).1,(supported_of_PRP g.core.probHaar _ hh).1⟩

end NativeOperators

#print axioms compress_word
#print axioms slabFlip
#print axioms slab_support


end YangMills.PurityGap.Packet4.OrderedWord
