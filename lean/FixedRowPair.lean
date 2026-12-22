import RoundedWindows

noncomputable section
namespace YM.Extraction.RoundedWindows
open Set Filter Lattice Banks
open scoped Topology
set_option autoImplicit false
variable {G : Gauge} (C : Family G) {a : Axis}

/-- Compact support in an open slab gives true two-sided room, also for empty tests
and arity zero. Strictness is on the *closed support*, not just its nonzero set. -/
theorem room_of_open (Q : Table.PastTest C.book a) {b w : ℝ}
    (ho : ∀ x ∈ tsupport Q.f, ∀ i, b < x i a ∧ x i a < b+w) : Room C Q b w := by
  classical
  rcases (tsupport Q.f).eq_empty_or_nonempty with hE|hE
  · exact ⟨1,zero_lt_one,by simp [hE]⟩
  have roomOne (i : Fin Q.n) : ∃ e : ℝ, 0<e ∧ ∀ x ∈ tsupport Q.f,
      b+e ≤ x i a ∧ x i a ≤ b+w-e := by
    have hc : ContinuousOn (fun x : Points Q.n => x i a) (tsupport Q.f) :=
      (show Continuous _ from by fun_prop).continuousOn
    obtain ⟨x,hx,hmin⟩ := Q.f.hasCompactSupport.exists_isMinOn hE hc
    obtain ⟨y,hy,hmax⟩ := Q.f.hasCompactSupport.exists_isMaxOn hE hc
    let e := min (x i a - b) (b+w - y i a)
    refine ⟨e,lt_min (sub_pos.mpr (ho x hx i).1) (sub_pos.mpr (ho y hy i).2),?_⟩
    intro z hz
    have h1 : x i a ≤ z i a := hmin hz
    have h2 : z i a ≤ y i a := hmax hz
    constructor
    · linarith [show e ≤ x i a-b from min_le_left ..]
    · linarith [show e ≤ b+w-y i a from min_le_right ..]
  have aux (I : Finset (Fin Q.n)) : ∃ e : ℝ, 0<e ∧ ∀ x ∈ tsupport Q.f,
      ∀ i∈I, b+e ≤ x i a ∧ x i a ≤ b+w-e := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨e,he,h⟩ := ih
      obtain ⟨d,hd,g⟩ := roomOne i
      refine ⟨min e d,lt_min he hd,?_⟩
      intro x hx z hz
      rcases Finset.mem_insert.mp hz with rfl|hI
      · obtain ⟨h1,h2⟩ := g x hx
        constructor <;> linarith [min_le_right e d]
      · obtain ⟨h1,h2⟩ := h x hx z hI
        constructor <;> linarith [min_le_left e d]
  obtain ⟨e,he,h⟩ := aux Finset.univ
  exact ⟨e,he,fun x hx i => h x hx i (Finset.mem_univ i)⟩

/-- Two strict physical caps at the positive half of the same torus, with an
actual two-step exterior reserve. The first marked window is reflected by P1-4. -/
def PairFit (Q W : Table.PastTest C.book a) (N p : ℕ) (u s v : ℝ) : Prop :=
  let h := C.S.a N
  let m := steps h u
  let k := steps h s
  let l := steps h v
  stemFits C Q N p 0 (m+1) ∧ stemFits C W N p (k : Per (C.side N p)) (l+1) ∧
  0 < k ∧ 2*(m+1) < (C.side N p).val ∧ 2*(k+l+1) < (C.side N p).val ∧
  ∃ t : ℕ, (m+1)+k+(l+1)+(t+2)=(C.side N p).val

theorem pairFit_fixedRow (f : Order) (p : ℕ) (Q W : Table.PastTest C.book a)
    {u s v : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (hv : 0 ≤ v)
    (hu' : u < C.S.radius p) (hsv : s+v < C.S.radius p)
    (hQ : Room C Q 0 u) (hW : Room C W s v) :
    ∀ᶠ j : ℕ in atTop, PairFit C Q W (f.mesh j) p u s v := by
  have H := C.S.radius_pos p
  have cr : 2*C.S.radius p = ((C.S.period p).val:ℝ) := by unfold Schedule.radius; ring
  have fQ := oneFit C f p Q (b := 0) (by norm_num) hu (by linarith) hQ
  have fW := oneFit C f p W hs.le hv (by linarith) hW
  have micro (e : ℝ) (he : 0<e) : ∀ᶠ j : ℕ in atTop, C.S.a (f.mesh j)*5 < e := by
    have h := (C.S.shrinks.comp f.mesh.cofinal).mul_const (5:ℝ)
    simpa only [zero_mul,Function.comp_apply] using h.eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [fQ,fW,micro _ (sub_pos.mpr hu'),micro _ (sub_pos.mpr hsv)] with j FQ FW eQ eW
  let N := f.mesh j
  let h := C.S.a N
  let m := steps h u
  let k := steps h s
  let l := steps h v
  let M := (C.side N p).val
  have hh : 0<h := C.S.a_pos N
  have span : h * (M:ℝ) = (C.S.period p).val := C.S.span_side N p
  have hm : h * (m:ℝ)<u+h := (steps_tile hh hu).2
  have hk : h * (k:ℝ)<s+h := (steps_tile hh hs.le).2
  have hl : h * (l:ℝ)<v+h := (steps_tile hh hv).2
  change h*5<C.S.radius p-u at eQ
  change h*5<C.S.radius p-(s+v) at eW
  have qm : 2*(m+1+2)<M := by
    have hp : h*(2*((m:ℝ)+1+2))<h*(M:ℝ) := by nlinarith
    exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp hp
  have qw : 2*(k+l+1)<M := by
    have hp : h*(2*((k:ℝ)+(l:ℝ)+1))<h*(M:ℝ) := by nlinarith
    exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp hp
  have kpos : 0<k := Nat.one_le_ceil_iff.mpr (div_pos hs hh)
  change stemFits C Q N p ((steps h 0 : ℕ) : Per (C.side N p)) (m+1) at FQ
  rw [show steps h 0 = 0 by simp [steps],Nat.cast_zero] at FQ
  change stemFits C Q N p 0 (m+1) ∧ stemFits C W N p (k : Per (C.side N p)) (l+1) ∧
    0 < k ∧ 2*(m+1)<M ∧ 2*(k+l+1)<M ∧ ∃ t : ℕ, (m+1)+k+(l+1)+(t+2)=M
  refine ⟨FQ,FW,kpos,by omega,qw, M-((m+1)+k+(l+1)+2),by omega⟩

end YM.Extraction.RoundedWindows
#print axioms YM.Extraction.RoundedWindows.room_of_open
#print axioms YM.Extraction.RoundedWindows.pairFit_fixedRow
