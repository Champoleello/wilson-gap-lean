import YM.Slice.Calendar

/-! Composition of native Wilson marks with both endpoint leaves free. -/
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
namespace YM.Slice.OpenConcat
open Function MeasureTheory Measure Lattice TimeKernel Wilson
open scoped BigOperators
variable {G : Gauge} {a : Axis} {n : Side} {m l : ℕ}

abbrev Joined (m l : ℕ) := m+1+l
abbrev Arena (m l : ℕ) (G : Gauge) (a : Axis) (n : Side) :=
  Leaf G a n × (LinksIn m G a n × LinksIn l G a n)

private def gather (u : Arena m l G a n) : LinksIn (Joined m l) G a n :=
  (Fin.append (Fin.snoc u.2.1.1 u.1) u.2.2.1, Fin.append (m := m+1) (n := l+1) u.2.1.2 u.2.2.2)

private def scatter (v : LinksIn (Joined m l) G a n) : Arena m l G a n :=
  (v.1 ((Fin.last m).castAdd l),
    ((fun i => v.1 (i.castSucc.castAdd l), fun i => v.2 (i.castAdd (l+1))),
      (fun i => v.1 (Fin.natAdd (m+1) i), fun i => v.2 (Fin.natAdd (m+1) i))))

private theorem gather_scatter (v : LinksIn (Joined m l) G a n) : gather (scatter v) = v := by
  apply Prod.ext
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [gather,scatter]
      · simp [gather,scatter]
    · simp [gather,scatter]
  · funext i
    refine Fin.addCases (m := m+1) (n := l+1) (fun j => ?_) (fun j => ?_) i <;> simp [gather,scatter]

private theorem scatter_gather (u : Arena m l G a n) : scatter (gather u) = u := by
  rcases u with ⟨z,⟨p,q⟩,r,s⟩
  simp [scatter,gather]

@[fun_prop] private lemma gather_cont : Continuous (gather (m := m) (l := l) (G := G) (a := a) (n := n)) := by
  unfold gather
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp; fun_prop
      · simp; fun_prop
    · simp; fun_prop
  · refine Fin.addCases (m := m+1) (n := l+1) (fun j => ?_) (fun j => ?_) i <;> simp <;> fun_prop

@[fun_prop] private lemma scatter_cont : Continuous (scatter (m := m) (l := l) (G := G) (a := a) (n := n)) := by
  unfold scatter
  fun_prop

private def glue : Arena m l G a n ≃ₜ LinksIn (Joined m l) G a n where
  toFun := gather
  invFun := scatter
  left_inv := scatter_gather
  right_inv := gather_scatter
  continuous_toFun := gather_cont
  continuous_invFun := scatter_cont

private def gatherMul : Arena m l G a n ≃* LinksIn (Joined m l) G a n where
  toEquiv := glue.toEquiv
  map_mul' u v := by
    apply Prod.ext
    · funext i
      change (gather (u*v)).1 i = (gather u).1 i * (gather v).1 i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [gather]
        · simp [gather]
      · simp [gather]
    · funext i
      change (gather (u*v)).2 i = (gather u).2 i * (gather v).2 i
      refine Fin.addCases (m := m+1) (n := l+1) (fun j => ?_) (fun j => ?_) i <;> simp [gather]

local instance linksMeasMul (k : ℕ) : MeasurableMul (LinksIn k G a n) := by
  unfold LinksIn
  infer_instance

private def arenaMeasure (G : Gauge) (a : Axis) (n : Side) (m l : ℕ) :
    Measure (Arena m l G a n) :=
  (trans n G a).prod ((middle n a G m).prod (middle n a G l))

private instance : IsProbabilityMeasure (arenaMeasure G a n m l) := by
  unfold arenaMeasure
  infer_instance

private instance : IsHaarMeasure (arenaMeasure G a n m l) := by
  unfold arenaMeasure
  letI : MeasurableMul (LinksIn m G a n × LinksIn l G a n) :=
    ⟨fun c => (measurable_fst.const_mul c.1).prodMk (measurable_snd.const_mul c.2),
      fun c => (measurable_fst.mul_const c.1).prodMk (measurable_snd.mul_const c.2)⟩
  letI : IsHaarMeasure ((middle n a G m).prod (middle n a G l)) :=
    Measure.prod.instIsHaarMeasure (G := LinksIn m G a n) (H := LinksIn l G a n) _ _
  exact Measure.prod.instIsHaarMeasure (G := Leaf G a n) (H := LinksIn m G a n × LinksIn l G a n) _ _
  
private lemma gather_preserve :
    MeasurePreserving (gather (m := m) (l := l) (G := G) (a := a) (n := n))
      (arenaMeasure G a n m l) (middle n a G (Joined m l)) := by
  let e : Arena m l G a n ≃* LinksIn (Joined m l) G a n := gatherMul
  have hc : Continuous e.toMonoidHom := gather_cont (m := m) (l := l) (G := G) (a := a) (n := n)
  exact MonoidHom.measurePreserving (f := e.toMonoidHom) (μ := arenaMeasure G a n m l)
    (ν := middle n a G (Joined m l)) hc e.surjective (by simp)


private def front (i : Fin (m+2)) : Fin (Joined m l+2) :=
  ⟨i.val, by dsimp [Joined]; omega⟩

private def back (i : Fin (l+2)) : Fin (Joined m l+2) := Fin.natAdd (m+1) i

private def leftWindow (v : Sequence (Joined m l) G a n) : Sequence m G a n :=
  (v.1 ∘ front, fun i => v.2 (i.castAdd (l+1)))

private def rightWindow (v : Sequence (Joined m l) G a n) : Sequence l G a n :=
  (v.1 ∘ back, fun i => v.2 (Fin.natAdd (m+1) i))

@[fun_prop] private lemma left_cont :
    Continuous (leftWindow (m := m) (l := l) (G := G) (a := a) (n := n)) := by
  unfold leftWindow Function.comp
  fun_prop

@[fun_prop] private lemma right_cont :
    Continuous (rightWindow (m := m) (l := l) (G := G) (a := a) (n := n)) := by
  unfold rightWindow Function.comp
  fun_prop

private lemma left_seed (x y : Leaf G a n) (u : Arena m l G a n) :
    leftWindow (seed x y (gather u)) = seed x u.1 u.2.1 := by
  apply Prod.ext
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : front (m := m) (l := l) (Fin.last (m+1)) =
          ((Fin.last m).castAdd l).succ.castSucc := by ext; rfl
      simp only [leftWindow, Function.comp_apply, seed, h, packet, Fin.snoc_castSucc,
        Fin.cons_succ, gather, Fin.append_left, Fin.snoc_last]
    · refine Fin.cases ?_ (fun j => ?_) j
      · have h : front (m := m) (l := l) (0 : Fin (m+2)) = 0 := by ext; rfl
        simp [leftWindow, seed, h, packet]
      · have h : front (m := m) (l := l) j.succ.castSucc =
            (j.castSucc.castAdd l).succ.castSucc := by ext; rfl
        simp only [leftWindow, Function.comp_apply, seed, h, packet, Fin.snoc_castSucc,
          Fin.cons_succ, gather, Fin.append_left]
  · funext i
    simp [leftWindow, seed, gather]

private lemma right_seed (x y : Leaf G a n) (u : Arena m l G a n) :
    rightWindow (seed x y (gather u)) = seed u.1 y u.2.2 := by
  apply Prod.ext
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : back (m := m) (l := l) (Fin.last (l+1)) = Fin.last (Joined m l+1) := by
        ext
        simp [back, Joined, Nat.add_assoc]
      simp [rightWindow, seed, h, packet]
    · refine Fin.cases ?_ (fun j => ?_) j
      · have h : back (m := m) (l := l) (0 : Fin (l+1)).castSucc =
            ((Fin.last m).castAdd l).succ.castSucc := by ext; simp [back]
        simp only [rightWindow, Function.comp_apply, seed, h, packet, Fin.snoc_castSucc, Fin.cons_succ,
          gather, Fin.append_left, Fin.snoc_last, Fin.cons_zero]
      · have h : back (m := m) (l := l) j.succ.castSucc =
            (Fin.natAdd (m+1) j).succ.castSucc := by ext; simp [back, Nat.add_assoc]
        simp only [rightWindow, Function.comp_apply, seed, h, packet, Fin.snoc_castSucc, Fin.cons_succ,
          gather, Fin.append_right]
  · funext i
    simp [rightWindow, seed, gather]

private lemma frames (β : ℝ) (s : Sequence (Joined m l) G a n) :
    weightFrame β s = weightFrame β (leftWindow s) * weightFrame β (rightWindow s) := by
  unfold weightFrame
  let f (i : Fin ((m+1)+(l+1))) : ℂ :=
    weight a β (s.1 i.castSucc) (s.1 i.succ) (s.2 i)
  change (∏ i, f i) = _
  rw [Fin.prod_univ_add]
  unfold f
  rfl

/-- Two native marks that meet at a common leaf. Their temporal threads are disjoint. -/
def concat (B H : Brick a G n) : Brick a G n where
  joints := Joined B.joints H.joints
  symbol := fun s => B.symbol (leftWindow s) * H.symbol (rightWindow s)
  reads := (B.reads.comp left_cont).mul (H.reads.comp right_cont)

@[simp] theorem concat_width (B H : Brick a G n) :
    (concat B H).width = B.width + H.width := rfl

/-- Exact composition on the native Haar leaf; no trace, closing boundary or gauge projection. -/
theorem concat_pulse (β : ℝ) (B H : Brick a G n) (x y : Leaf G a n) :
    (concat B H).pulse β x y =
      ∫ z, B.pulse β x z * H.pulse β z y ∂trans n G a := by
  let m := B.joints
  let l := H.joints
  let F : Arena m l G a n → ℂ := fun u =>
    evaluated β B.symbol (seed x u.1 u.2.1) * evaluated β H.symbol (seed u.1 y u.2.2)
  change (∫ v, evaluated β (concat B H).symbol (seed x y v) ∂middle n a G (Joined m l)) = _
  rw [← (gather_preserve (m := m) (l := l) (G := G) (a := a) (n := n)).integral_comp
    (glue (m := m) (l := l) (G := G) (a := a) (n := n)).measurableEmbedding]
  have hev (u : Arena m l G a n) :
      evaluated β (concat B H).symbol (seed x y (gather u)) = F u := by
    unfold F evaluated
    change (B.symbol (leftWindow (seed x y (gather u))) *
      H.symbol (rightWindow (seed x y (gather u)))) *
      weightFrame β (seed x y (gather u)) = _
    rw [frames,left_seed,right_seed]
    ring
  change (∫ u : Arena m l G a n, evaluated β (concat B H).symbol (seed x y (gather u))
    ∂arenaMeasure G a n m l) = _
  simp_rw [hev]
  have hF : Integrable F (arenaMeasure G a n m l) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.mul
    · have h : Continuous (fun u : Arena m l G a n => ((x,u.1),u.2.1)) := by fun_prop
      exact (eval_cont β _ B.reads).comp (seed_cont.comp h)
    · have h : Continuous (fun u : Arena m l G a n => ((u.1,y),u.2.2)) := by fun_prop
      exact (eval_cont β _ H.reads).comp (seed_cont.comp h)
  rw [arenaMeasure, integral_prod F hF]
  congr 1
  funext z
  exact integral_prod_mul
    (μ := middle n a G m) (ν := middle n a G l)
    (fun p => evaluated β B.symbol (seed x z p))
    (fun p => evaluated β H.symbol (seed z y p))


/-- The concatenated symbol is the chronological product even on the periodic driver. -/
@[simp] theorem concat_value (B H : Brick a G n) (t : Per n) (U : Config G n) :
    (concat B H).value t U = B.value t U * H.value (t+(B.width : Per n)) U := by
  change B.symbol (leftWindow (crop a t (Joined B.joints H.joints) (leaves a U))) *
    H.symbol (rightWindow (crop a t (Joined B.joints H.joints) (leaves a U))) = _
  have hf : leftWindow (crop a t (Joined B.joints H.joints) (leaves a U)) =
      crop a t B.joints (leaves a U) := by
    apply Prod.ext <;> funext i <;> rfl
  have hh : rightWindow (crop a t (Joined B.joints H.joints) (leaves a U)) =
      crop a (t+(B.width : Per n)) H.joints (leaves a U) := by
    apply Prod.ext <;> funext i <;>
      simp [rightWindow, Function.comp_apply, crop, back, Brick.width, Nat.cast_add, add_assoc]
  rw [hf,hh]
  rfl

#print axioms concat_pulse
#print axioms concat_value
end YM.Slice.OpenConcat
