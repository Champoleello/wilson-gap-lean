import FixedRowPair

noncomputable section
namespace YM.Extraction.CoverCutover
open Set Filter Function Lattice MeasureTheory Table.Pairing Word
open YM.Slice.Time Banks RoundedWindows
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option Elab.async false
variable {G : Gauge} (C : Family G) {a : Axis}

theorem exact_base_brick (f : Order) (p L : ℕ) (Q : Table.PastTest C.book a)
    (hL0 : 0 < L) (hLp : (L:ℝ) < (C.S.period p).val) (hL : ∀ x ∈ tsupport Q.f, ∀ i, x i a < (L:ℝ)) :
    ∀ᶠ j : ℕ in atTop, ∃ B : YM.Slice.Brick a G (C.side (f.mesh j) p),
      B.width = (C.S.denominator (f.mesh j)).val*L ∧ stem C Q (f.mesh j) p = B.value 0 := by
  obtain ⟨r,hr,hQ⟩ := room_of_open C Q (b := 0) (w := (L:ℝ)) (by
    intro x hx i
    exact ⟨Q.past x hx i,by simpa only [zero_add] using hL x hx i⟩)
  have hL0' : (0:ℝ) < L := by exact_mod_cast hL0
  let e := min (r/2) ((L:ℝ)/2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have er : e ≤ r/2 := min_le_left .. 
  have eL : e ≤ (L:ℝ)/2 := min_le_right ..
  have hroom : Room C Q 0 ((L:ℝ)-e) := by
    refine ⟨e,he,?_⟩
    intro x hx i
    have H := hQ x hx i
    simp only [zero_add] at H ⊢
    constructor <;> linarith
  have H := oneFit C f p Q (b:=0) le_rfl (w := (L:ℝ)-e) (by linarith) (by linarith) hroom
  filter_upwards [H,(C.S.shrinks.comp f.mesh.cofinal).eventually (gt_mem_nhds he)] with j hfit ha
  let N := f.mesh j
  let w := (C.S.denominator N).val*L
  have aP := C.S.a_pos N
  have hw : 0 < w := Nat.mul_pos (C.S.denominator N).property hL0
  have hs : C.S.a N * (w:ℝ) = L := by
    change ((C.S.denominator N).val : ℝ)⁻¹ * (((C.S.denominator N).val * L:ℕ):ℝ) = _
    rw [Nat.cast_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (C.S.denominator N).property.ne.symm),one_mul]
  have hper : w < (C.side N p).val := by
    have hh : C.S.a N * (w:ℝ) < C.S.a N * ((C.side N p).val:ℝ) := by
      rwa [hs,C.S.span_side N p]
    exact_mod_cast (mul_lt_mul_iff_right₀ aP).1 hh
  have ha' : C.S.a N < e := ha
  have wc : RoundedWindows.steps (C.S.a N) ((L:ℝ)-e)+1 ≤ w := by
    have hh : ((L:ℝ)-e)/(C.S.a N) ≤ ((w-1:ℕ):ℝ) := by
      rw [div_le_iff₀ aP,Nat.cast_sub (by omega : 1≤w), Nat.cast_one,sub_mul,one_mul,mul_comm (w:ℝ),hs]
      linarith
    have hh' : RoundedWindows.steps (C.S.a N) ((L:ℝ)-e) ≤ w-1 := Nat.ceil_le.mpr hh
    omega
  have H' : stemFits C Q N p 0 (RoundedWindows.steps (C.S.a N) ((L:ℝ)-e)+1) := by
    change stemFits C Q N p ((RoundedWindows.steps (C.S.a N) 0 : ℕ) : Per (C.side N p)) _ at hfit
    rwa [show RoundedWindows.steps (C.S.a N) 0 = 0 by simp [RoundedWindows.steps],Nat.cast_zero] at hfit
  have fB : stemFits C Q N p 0 (w-1+1) := by
    intro x hx i z hz
    exact (H' x hx i z hz).trans_le (by omega)
  obtain ⟨B,hB,hR⟩ := stemFits_brick C Q 0 (w-1) fB (by omega)
  have hw' : w-1+1=w := Nat.sub_add_cancel (by omega : 1 ≤ w)
  change ∃ B : YM.Slice.Brick a G (C.side N p), B.width = w ∧ stem C Q N p = B.value 0
  exact ⟨B,hB.trans hw',hR⟩

end YM.Extraction.CoverCutover
#print axioms YM.Extraction.CoverCutover.exact_base_brick
