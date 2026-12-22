/-
SPDX-FileCopyrightText: 2026 Andrea Lelio Ciampolillo (original project contributions)
SPDX-License-Identifier: Apache-2.0
-/
import YM.Work.B14
import YM.Boundary.Contour
import Mathlib.Data.Fin.Tuple.Sort

/-! Independent replacement candidate. Use the actual positive configurations, not the range
of the Wightman-to-OS map. First split all time ties near the original unsorted configuration.
Only after that, sort each approximating word separately; no continuity of sorting is needed. -/
set_option autoImplicit false
noncomputable section
namespace YMAudit
open YM
open Boundary OS Word Table.Pairing Set Filter Function
open scoped Topology InnerProductSpace
variable {G : Gauge} {R : Register G} {T : Table R} (V : Chamber T timeAxis)

/-- The same generator set as the frozen consumer. -/
def orderedPointVectors : Set V.H :=
  {z | ∃ (n : ℕ) (x : Points n) (v : Fin n → R.Token) (h : single x timeAxis),
     StrictMono (fun i => YM.time (x i)) ∧ V.GNS.plant ⟨Word.realize v x,living v h⟩ = z }

/-- Two scalar pairings, rather than a density or range argument, give equality of plants. -/
private theorem sameVectorOfPermutation (hs : T.Symmetric) (a b : Future R timeAxis)
    (h : List.Perm a.val b.val) : V.GNS.plant a = V.GNS.plant b := by
  have right (q : Future R timeAxis) :
      inner ℂ (V.GNS.plant q) (V.GNS.plant a) = inner ℂ (V.GNS.plant q) (V.GNS.plant b) := by
    simp only [V.GNS.measure]
    exact Table.order T hs (twoSides q.property b.property) (h.symm.append_left _)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, right a, right b, sub_self]

private theorem belongsAfterSorting (hs : T.Symmetric) {n : ℕ} (x : Points n)
    (v : Fin n → R.Token) (hx : single x timeAxis) (hn : Injective fun i => YM.time (x i)) :
    V.GNS.plant ⟨Word.realize v x, living v hx⟩ ∈ orderedPointVectors V := by
  let times (i : Fin n) := YM.time (x i)
  let σ := Tuple.sort times
  let xs := Points.rearrange σ x
  have ha : single xs timeAxis := ⟨Points.rearrange_in σ hx.1, fun i => hx.2 (σ i)⟩
  have ho : StrictMono (fun i => YM.time (xs i)) :=
    (Tuple.monotone_sort times).strictMono_of_injective (hn.comp σ.injective)
  have hp : List.Perm (Word.realize (v ∘ σ) xs) (Word.realize v x) :=
    σ.ofFn_comp_perm (fun i => (x i, v i))
  exact ⟨n, xs, v ∘ σ, ha, ho, sameVectorOfPermutation V hs _ _ hp⟩

private theorem nearbyDistinct {n : ℕ} (x : Points n) :
    let move (s : ℝ) : Points n := place (trace x) (fun i => YM.time (x i) + s * (i.val : ℝ))
    ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), Injective (fun i => YM.time (move s i)) := by
  dsimp only
  let u (s : ℝ) (i : Fin n) := YM.time (x i) + s * (i.val : ℝ)
  simp only [place, points_apply, time_position]
  change ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), ∀ i j : Fin n, u s i = u s j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hi (k : Fin n) : Continuous (fun s => u s k) := by unfold u; fun_prop
  by_cases he : YM.time (x i) = YM.time (x j)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h
    have hs0 : 0 < s := hs
    change YM.time (x i) + s * (i.val : ℝ) = YM.time (x j) + s * (j.val : ℝ) at h
    rw [he] at h
    have hmul := add_left_cancel h
    have hreal := mul_left_cancel₀ hs0.ne' hmul
    exact Fin.ext (by exact_mod_cast hreal)
  · have hn : ∀ᶠ s in 𝓝 (0 : ℝ), u s i ≠ u s j :=
      (isOpen_ne_fun (hi i) (hi j)).mem_nhds (by simpa [u] using he)
    exact (Eventually.filter_mono nhdsWithin_le_nhds hn).mono fun _ hs hh => (hs hh).elim

/-- Dense span without assuming onto, compatibility with an auxiliary table, or
no initially equal times. The topology is on the unsorted positive addresses. -/
theorem dense_ordered_point_vectors (hs : T.Symmetric) (hp : T.Smooth) :
    Dense (Submodule.span ℂ (orderedPointVectors V) : Set V.H) := by
  classical
  let M := Submodule.span ℂ (orderedPointVectors V)
  have sub : Submodule.span ℂ (Set.range V.GNS.plant) ≤ M.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    obtain ⟨n,d,⟨p,v⟩,rfl⟩ := Work.B14.addresses w
    let x := p.val
    let move (s : ℝ) : Points n := place (trace x) (fun i => YM.time (x i) + s * (i.val : ℝ))
    have hm : Continuous move := by unfold move place points position; fun_prop
    have hzero : move 0 = x := by ext1; simp [move,place,trace]
    have hpos : ∀ᶠ s in 𝓝[Set.Ioi 0] (0 : ℝ), single (move s) timeAxis := by
      have hd := nearbyDistinct x
      filter_upwards [hd, self_mem_nhdsWithin] with s hi hs'
      refine ⟨fun i j he => hi (congrArg YM.time he), fun i => ?_⟩
      have hn : 0 < s := hs'
      change 0 < YM.time (move s i)
      simp only [move, place, points_apply, time_position]
      change 0 < (p.val i) timeAxis + s * (i.val : ℝ)
      exact add_pos_of_pos_of_nonneg (p.property.2 i) (show 0 ≤ s * (i.val : ℝ) by positivity)
    let u (s : ℝ) : {y : Points n // single y timeAxis} :=
      if hh : single (move s) timeAxis then ⟨move s,hh⟩ else p
    have hu : Tendsto u (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 p) := by
      apply tendsto_subtype_rng.mpr
      have h := (hm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [hzero] at h
      exact h.congr' (hpos.mono fun s hs' => by simp [u, hs'])
    have ht : Tendsto (fun s : ℝ => ((u s,v) : Work.B14.Address R timeAxis d))
        (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (p,v)) := hu.prodMk_nhds tendsto_const_nhds
    apply M.isClosed_topologicalClosure.mem_of_tendsto
      (((Work.B14.plant_cont V.GNS hs hp d).tendsto (p,v)).comp ht)
    filter_upwards [nearbyDistinct x, hpos] with s hn hs'
    apply M.le_topologicalClosure
    apply Submodule.subset_span
    have hmem := belongsAfterSorting V hs (move s) (fun i => ⟨d i, v i⟩) hs' hn
    simpa [u, hs', Work.B14.mkFuture] using hmem
  intro z
  exact closure_minimal sub M.isClosed_topologicalClosure (V.GNS.dense z)

#print axioms dense_ordered_point_vectors
end YMAudit
