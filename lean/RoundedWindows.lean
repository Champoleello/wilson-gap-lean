import NativeStemCycle
import YM.Extraction.Round

noncomputable section
namespace YM.Extraction.RoundedWindows
open Set Filter Lattice Banks
open scoped Topology
set_option autoImplicit false

/-- The nonnegative step index for the pin's right-closed cell convention. -/
def steps (h u : ℝ) : ℕ := ⌈u/h⌉₊

theorem steps_tile {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) :
    u ≤ h * steps h u ∧ h * steps h u < u+h := by
  have hc : ⌈u/h⌉ = (steps h u : ℤ) := (Int.natCast_ceil_eq_ceil (div_nonneg hu hh.le)).symm
  have hb := (tile_bounds hh u _).1 hc
  change h * (((steps h u : ℤ):ℝ)-1) < u ∧ u ≤ h * ((steps h u : ℤ):ℝ) at hb
  push_cast at hb
  exact ⟨hb.2,by linarith [hb.1]⟩

theorem steps_limit (S : Schedule) (f : Order) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun j => S.a (f.mesh j) * steps (S.a (f.mesh j)) s) atTop (𝓝 s) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => s)
    (h := fun j => s + S.a (f.mesh j)) tendsto_const_nhds
    (by simpa using (S.shrinks.comp f.mesh.cofinal).const_add s)
  · exact .of_forall fun j => (steps_tile (S.a_pos _) hs).1
  · exact .of_forall fun j => (steps_tile (S.a_pos _) hs).2.le

variable {G : Gauge} (C : Family G) {a : Axis}

/-- Every point coordinate of the fixed test has physical clearance on both sides. -/
def Room (Q : Table.PastTest C.book a) (b w : ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ x ∈ tsupport Q.f, ∀ i, b+e ≤ x i a ∧ x i a ≤ b+w-e

private def radiusSteps (Q : Table.PastTest C.book a) : ℕ :=
  Finset.univ.sup fun i : Fin Q.n =>
    (C.localSection (Q.v i).1).stencil.sup fun u => (u a).natAbs

private theorem radius_spec (Q : Table.PastTest C.book a) (i : Fin Q.n)
    (u : Cover) (hu : u ∈ (C.localSection (Q.v i).1).stencil) :
    -(radiusSteps C Q : ℤ) ≤ u a ∧ u a ≤ (radiusSteps C Q : ℤ) := by
  have h : (u a).natAbs ≤ radiusSteps C Q :=
    (Finset.le_sup (f := fun z : Cover => (z a).natAbs) hu).trans
      (Finset.le_sup (f := fun i : Fin Q.n =>
        (C.localSection (Q.v i).1).stencil.sup fun z => (z a).natAbs) (Finset.mem_univ i))
  have hz : ((u a).natAbs : ℤ) ≤ radiusSteps C Q := by exact_mod_cast h
  rw [Int.natCast_natAbs] at hz
  exact abs_le.mp hz

private theorem scale_small (C : Family G) (f : Order) {e : ℝ} (he : 0 < e) (c : ℝ) :
    ∀ᶠ j : ℕ in atTop, C.S.a (f.mesh j) * c < e := by
  have h := (C.S.shrinks.comp f.mesh.cofinal).mul_const c
  simpa only [zero_mul,Function.comp_apply] using h.eventually (gt_mem_nhds (by simpa using he))

/-- The width in P1-4 is m+1, the base is the *rounded* physical delay.
Uses native lifted centers and the entire token footprint. -/
theorem oneFit (f : Order) (p : ℕ) (Q : Table.PastTest C.book a)
    {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hcap : w < (C.S.period p).val)
    (hr : Room C Q b w) :
    ∀ᶠ j : ℕ in atTop, let N := f.mesh j; let h := C.S.a N
      stemFits C Q N p ((steps h b : ℕ) : Per (C.side N p)) (steps h w + 1) := by
  obtain ⟨e,he,hroom⟩ := hr
  let ρ := radiusSteps C Q
  filter_upwards [scale_small C f he ((ρ:ℝ)+1),
    scale_small C f (sub_pos.mpr hcap) 2] with j hj ht
  let N := f.mesh j
  let h := C.S.a N
  let k := steps h b
  let m := steps h w
  have hh : 0 < h := C.S.a_pos N
  have hkb := steps_tile hh hb
  have hmw := steps_tile hh hw
  change b ≤ h*(k:ℝ) ∧ h*(k:ℝ)<b+h at hkb
  change w ≤ h*(m:ℝ) ∧ h*(m:ℝ)<w+h at hmw
  change h*((ρ:ℝ)+1)<e at hj
  change h*2 < ((C.S.period p).val:ℝ)-w at ht
  have hspan : h*((C.side N p).val:ℝ)=(C.S.period p).val := C.S.span_side N p
  apply stemFits_of_center_margins C Q (k : Per (C.side N p)) (m+1) ρ
  · have hh' : h*((m:ℝ)+1) ≤ h*((C.side N p).val:ℝ) := by linarith [hmw.2]
    have := (mul_le_mul_iff_right₀ hh).mp hh'
    exact_mod_cast this
  · intro x hx i
    let d := lift (x i) a
    have hc := hroom (Order.cells C N p x) (subset_closure hx) i
    change b+e ≤ h*(d:ℝ) ∧ h*(d:ℝ) ≤ b+w-e at hc
    refine ⟨d-(k:ℤ),?_,?_,?_⟩
    · simp [Int.cast_sub,d,lift]
    · have hp : h*(ρ:ℝ) ≤ h*((d:ℝ)-(k:ℝ)) := by nlinarith [hc.1,hkb.2]
      exact_mod_cast (mul_le_mul_iff_right₀ hh).mp hp
    · have hp : h*((d:ℝ)-(k:ℝ)+(ρ:ℝ)) < h*((m:ℝ)+1) := by nlinarith [hc.2,hkb.1,hmw.1]
      exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp hp
  · exact radius_spec C Q

end YM.Extraction.RoundedWindows
#print axioms YM.Extraction.RoundedWindows.steps_tile
#print axioms YM.Extraction.RoundedWindows.steps_limit
#print axioms YM.Extraction.RoundedWindows.oneFit
