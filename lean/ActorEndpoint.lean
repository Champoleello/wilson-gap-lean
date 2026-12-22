import YM.EveryPhase.Vacuum

/-! Endpoint corollaries for already reconstructed actual Wightman actors.
The positive open-band nullity is an explicit hypothesis, not a result of this module. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace YangMills.PurityGap.Packet6
open YM YM.Spectral YM.Spec YM.EveryPhase YM.Next.BOUNDARY Set MeasureTheory
open scoped InnerProductSpace Topology

section PVM
variable {H : Hilbert} {X : Type*} [MeasurableSpace X] (P : PVM H X)

private theorem at_union_zero {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (x : H)
    (hxs : P.region s x = 0) (hxt : P.region t x = 0) : P.region (s ∪ t) x = 0 :=
  (P.null_pair (hs.union ht) x).mp
    (measure_union_null ((P.null_pair hs x).mpr hxs) ((P.null_pair ht x).mpr hxt))

private theorem union_zero_right {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : P.region t = 0) : P.region (s ∪ t) = P.region s := by
  ext1 x
  let y := x - P.region s x
  have hy : P.region s y = 0 := by
    change P.region s (x - P.region s x) = 0
    rw [map_sub, P.idempotent hs x, sub_self]
  have hz : P.region (s ∪ t) y = 0 := at_union_zero P hs ht y hy (by rw [h]; rfl)
  have hi : (s ∪ t) ∩ s = s := Set.inter_eq_right.mpr Set.subset_union_left
  have hfix : P.region (s ∪ t) (P.region s x) = P.region s x := by
    rw [← ContinuousLinearMap.comp_apply, P.joins (hs.union ht) hs, hi]
  change P.region (s ∪ t) (x - P.region s x) = 0 at hz
  rw [map_sub, hfix] at hz
  exact sub_eq_zero.mp hz

private theorem compl_fixes_of_zero {s : Set X} (hs : MeasurableSet s) (x : H)
    (hx : P.region s x = 0) : P.region sᶜ x = x := by
  let y := x - P.region sᶜ x
  have ha : P.region s (P.region sᶜ x) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, P.joins hs hs.compl, Set.inter_compl_self, P.none]
    rfl
  have hy : P.region s y = 0 := by
    change P.region s (x - P.region sᶜ x) = 0
    rw [map_sub, hx, ha, sub_zero]
  have hz : P.region sᶜ y = 0 := by
    change P.region sᶜ (x - P.region sᶜ x) = 0
    rw [map_sub, P.idempotent hs.compl x, sub_self]
  have h := at_union_zero P hs hs.compl y hy hz
  rw [Set.union_compl_self, P.all] at h
  exact (sub_eq_zero.mp (show x - P.region sᶜ x = 0 from h)).symm
end PVM

/-- The excluded positive open interval, with the energy coordinate of the pin. -/
def openBand (Δ : ℝ) : Set E4 := {p | 0 < p timeAxis ∧ p timeAxis < Δ}
/-- The interval retaining the vacuum at zero, but not including Δ. -/
def halfBand (Δ : ℝ) : Set E4 := {p | 0 ≤ p timeAxis ∧ p timeAxis < Δ}
def lowBand (Δ : ℝ) : Set E4 := {p | p timeAxis < Δ}
def highBand (Δ : ℝ) : Set E4 := {p | Δ ≤ p timeAxis}
def forbidden (Δ : ℝ) : Set E4 := {p | ¬ (p timeAxis = 0 ∨ Δ ≤ p timeAxis)}

private theorem open_m (Δ : ℝ) : MeasurableSet (openBand Δ) :=
  ((isOpen_lt continuous_const Mink.clock_cont).inter (isOpen_lt Mink.clock_cont continuous_const)).measurableSet
private theorem low_m (Δ : ℝ) : MeasurableSet (lowBand Δ) :=
  (isOpen_lt Mink.clock_cont continuous_const).measurableSet
private theorem half_eq (Δ : ℝ) (hp : 0 < Δ) : halfBand Δ = zeroE ∪ openBand Δ := by
  ext p
  change (0 ≤ p timeAxis ∧ p timeAxis < Δ) ↔ (p timeAxis = 0 ∨ 0 < p timeAxis ∧ p timeAxis < Δ)
  constructor
  · intro h
    rcases eq_or_lt_of_le h.1 with h0 | hlt
    · exact Or.inl h0.symm
    · exact Or.inr ⟨hlt,h.2⟩
  · rintro (h0 | ⟨h0,h1⟩)
    · rw [h0]; exact ⟨le_rfl,hp⟩
    · exact ⟨h0.le,h1⟩
private theorem low_eq (Δ : ℝ) (hp : 0 < Δ) : lowBand Δ = halfBand Δ ∪ lowBand 0 := by
  ext p
  change (p timeAxis < Δ) ↔ (0 ≤ p timeAxis ∧ p timeAxis < Δ) ∨ p timeAxis < 0
  constructor
  · intro h
    exact (le_or_gt 0 (p timeAxis)).elim (fun e => Or.inl ⟨e,h⟩) Or.inr
  · rintro (⟨_,h⟩ | h)
    · exact h
    · exact h.trans hp
private theorem forbidden_eq (Δ : ℝ) (hp : 0 < Δ) : forbidden Δ = openBand Δ ∪ lowBand 0 := by
  ext p
  change (¬ (p timeAxis = 0 ∨ Δ ≤ p timeAxis)) ↔ (0 < p timeAxis ∧ p timeAxis < Δ) ∨ p timeAxis < 0
  constructor
  · intro h
    rcases lt_or_gt_of_ne (show p timeAxis ≠ 0 from fun e => h (Or.inl e)) with h0 | h0
    · exact Or.inr h0
    · exact Or.inl ⟨h0,lt_of_not_ge (fun e => h (Or.inr e))⟩
  · rintro (⟨h0,h1⟩ | h0) (h | h)
    · exact (ne_of_gt h0) h
    · exact (not_le_of_gt h1) h
    · exact (ne_of_lt h0) h
    · exact (not_le_of_gt (h0.trans hp)) h

variable {G : Gauge} {C : Family G} {f : Extraction.Order} {S : Table C.book}
variable {F : Final C f S} (L : Almanac F)

private theorem negative_null (i : F.α.space.X) : (L.actors i).momentum.region (lowBand 0) = 0 := by
  let P := (L.actors i).momentum
  have hsub : lowBand 0 ∩ Mink.coneᶜ = lowBand 0 := by
    apply Set.inter_eq_left.mpr
    intro p hp h
    have H := (Mink.cone_self p).mp h
    exact (not_lt_of_ge H.1) hp
  change P.region (lowBand 0) = 0
  rw [← hsub, ← P.joins (low_m 0) Mink.closed_cone.isOpen_compl.measurableSet,
    show P.region Mink.coneᶜ = 0 from (L.cores i).forward]
  ext1 x
  simp

/-- On each ACTUAL actor, the half-open low-energy PVM is rank one.
This uses the native energy-zero theorem; open-band nullity alone would not suffice. -/
theorem halfBand_rank_one (i : F.α.space.X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hz : (L.actors i).momentum.region (openBand Δ) = 0) :
    (L.actors i).momentum.region (halfBand Δ) =
      (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum := by
  rw [half_eq Δ hΔ, union_zero_right _ zeroE_m (open_m Δ) hz]
  ext1 x
  exact all_plant L i x

/-- The complement of {E=0} ∪ {Δ≤E} has zero actual actor PVM. -/
theorem forbidden_null (i : F.α.space.X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hz : (L.actors i).momentum.region (openBand Δ) = 0) :
    (L.actors i).momentum.region (forbidden Δ) = 0 := by
  rw [forbidden_eq Δ hΔ, union_zero_right _ (open_m Δ) (low_m 0) (negative_null L i), hz]

/-- The whole interval E<Δ projects to zero on every vector orthogonal to Ω. -/
theorem lowBand_zero_of_orthogonal (i : F.α.space.X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hz : (L.actors i).momentum.region (openBand Δ) = 0)
    (x : (L.actors i).operators.H) (hx : inner ℂ (L.actors i).operators.vacuum x = 0) :
    (L.actors i).momentum.region (lowBand Δ) x = 0 := by
  have hm : MeasurableSet (halfBand Δ) := by rw [half_eq Δ hΔ]; exact zeroE_m.union (open_m Δ)
  rw [low_eq Δ hΔ, union_zero_right _ hm (low_m 0) (negative_null L i), halfBand_rank_one L i hΔ hz]
  change (inner ℂ (L.actors i).operators.vacuum x) • (L.actors i).operators.vacuum = 0
  rw [hx, zero_smul]

/-- Equivalently, E≥Δ contains the entire spectral support of a vacuum-orthogonal vector.
The energy Δ itself is admitted. No unbounded-operator domain premise is needed. -/
theorem highBand_fixes_of_orthogonal (i : F.α.space.X) {Δ : ℝ} (hΔ : 0 < Δ)
    (hz : (L.actors i).momentum.region (openBand Δ) = 0)
    (x : (L.actors i).operators.H) (hx : inner ℂ (L.actors i).operators.vacuum x = 0) :
    (L.actors i).momentum.region (highBand Δ) x = x := by
  have hset : (lowBand Δ)ᶜ = highBand Δ := by
    ext p
    change (¬ p timeAxis < Δ) ↔ Δ ≤ p timeAxis
    exact not_lt
  rw [← hset]
  exact compl_fixes_of_zero _ (low_m Δ) x (lowBand_zero_of_orthogonal L i hΔ hz x hx)

/-- Phasewise package with literally the written positive-band predicate as input. -/
theorem every_actor_endpoint {Δ : ℝ} (hΔ : 0 < Δ)
    (hz : ∀ i : F.α.space.X,
      (L.actors i).momentum.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < Δ} = 0) :
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (halfBand Δ) =
        (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum ∧
      (L.actors i).momentum.region (forbidden Δ) = 0 ∧
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (L.actors i).momentum.region (highBand Δ) x = x := by
  intro i
  exact ⟨halfBand_rank_one L i hΔ (hz i), forbidden_null L i hΔ (hz i),
    highBand_fixes_of_orthogonal L i hΔ (hz i)⟩

/-- The arithmetic endpoint Δ is in the allowed region, not the tested open band. -/
theorem endpoint_allowed {Δ : ℝ} {p : E4} (h : p timeAxis = Δ) :
    p ∈ highBand Δ ∧ p ∉ halfBand Δ ∧ p ∉ openBand Δ ∧ p ∉ forbidden Δ := by
  change (Δ ≤ p timeAxis) ∧ ¬ (0 ≤ p timeAxis ∧ p timeAxis < Δ) ∧
    ¬ (0 < p timeAxis ∧ p timeAxis < Δ) ∧ ¬ ¬ (p timeAxis = 0 ∨ Δ ≤ p timeAxis)
  simp [h]

#check @halfBand_rank_one
#check @forbidden_null
#check @highBand_fixes_of_orthogonal
#check @every_actor_endpoint
#check @endpoint_allowed
#print axioms YM.EveryPhase.all_plant
#print axioms halfBand_rank_one
#print axioms forbidden_null
#print axioms lowBand_zero_of_orthogonal
#print axioms highBand_fixes_of_orthogonal
#print axioms every_actor_endpoint
#print axioms endpoint_allowed
end YangMills.PurityGap.Packet6
