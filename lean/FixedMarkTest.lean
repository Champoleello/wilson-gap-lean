import ExactGridMove

noncomputable section
namespace YM.Extraction.ComposedMark
open Set Filter Function Lattice MeasureTheory Table.Pairing Word MovingTest
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
variable {G : Gauge} {R : Register G} {a : Axis}

def delays (d n : ℕ) (j : Fin 3) : ℕ := (n+j.val)*d
def coefficients (q : ℝ) (j : Fin 3) : ℂ := ![(q:ℂ), -(1+(q:ℂ)), 1] j

def strictCap (Q : Table.PastTest R a) (L : ℕ) : Prop :=
  ∀ x ∈ tsupport Q.f, ∀ i, x i a < (L:ℝ)

def delayed (Q : Table.PastTest R a) (s : ℕ) : Table.PastTest R a :=
  translated Q s (Nat.cast_nonneg _)

def rawTest (Q : Table.PastTest R a) (s : ℕ) : Test (Q.n+Q.n) :=
  withOther Q (delayed Q s)

def fixedPair (Q : Table.PastTest R a) (L s : ℕ) : Test (Q.n+Q.n) :=
  shiftTest (rawTest Q s) a L

theorem fixedPair_positive (Q : Table.PastTest R a) (L s : ℕ) (hL : strictCap Q L) :
    ∀ x ∈ tsupport (fixedPair Q L s), Points.allAbove a 0 x := by
  intro x hx i
  obtain ⟨y,hy,rfl⟩ := shiftTest_swept (rawTest Q s) a (L:ℝ) hx
  have H := forward Q (delayed Q s) hy
  have h₁ : earlier (n := Q.n) (m := Q.n) a y ∈ tsupport Q.f := H.1
  have h₂ : after (n := Q.n) (m := Q.n) y ∈ tsupport (delayed Q s).f := H.2
  change 0 < shift a (L:ℝ) y i a
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hh := hL _ h₁ j
    change ride a (y (Fin.castAdd Q.n j)) a < (L:ℝ) at hh
    simp [ride] at hh
    rw [shift_time]
    linarith
  · intro j
    have hh := (delayed Q s).past _ h₂ j
    change (0:ℝ)<y (Fin.natAdd Q.n j) a at hh
    rw [shift_time]
    positivity

private lemma sumSupport {n : ℕ} (X : Fin 3 → Test n) (c : Fin 3 → ℂ) :
    tsupport (fun x => ∑ j, c j * X j x) ⊆ ⋃ j, tsupport (X j) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_tsupport (X j))
  intro x hx
  by_contra hh
  have hz (j : Fin 3) : X j x = 0 := by
    by_contra hn
    exact hh (mem_iUnion.mpr ⟨j,subset_closure hn⟩)
  apply hx
  simp [hz]

def combineTests {m : ℕ} (X : Fin 3 → Test m) (c : Fin 3 → ℂ) : Test m :=
  ⟨fun x => ∑ j, c j * X j x,
    ContDiff.sum (fun j _ => (contDiff_const).mul (X j).contDiff),
    IsCompact.of_isClosed_subset (isCompact_iUnion (fun j : Fin 3 => (X j).hasCompactSupport))
      (isClosed_tsupport _) (sumSupport _ _),
    fun _ hx => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (sumSupport X c hx)
      exact (X j).tsupport_subset hj⟩

/-- Fixed continuum mark K_n, with no reference to N, p, a mesh or a coupling. -/
def K (Q : Table.PastTest R a) (L d n : ℕ) (q : ℝ) (hL : strictCap Q L) : Table.PastTest R a where
  n := Q.n+Q.n
  v := tied Q.v Q.v a
  f := combineTests (fun j => fixedPair Q L (delays d n j)) (coefficients q)
  past := by
    intro x hx
    have H := sumSupport (fun j => fixedPair Q L (delays d n j)) (coefficients q) hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp H
    exact fixedPair_positive Q L (delays d n j) hL x hj

@[simp] theorem K_apply (Q : Table.PastTest R a) (L d n : ℕ) (q : ℝ) (hL : strictCap Q L) (x : Points (Q.n+Q.n)) :
    (K Q L d n q hL).f x = ∑ j, coefficients q j * fixedPair Q L (delays d n j) x := rfl

theorem K_contains (Q : Table.PastTest R a) (L d n : ℕ) (q : ℝ) (hL : strictCap Q L) :
    tsupport (K Q L d n q hL).f ⊆ ⋃ j, tsupport (fixedPair Q L (delays d n j)) := by
  exact sumSupport (fun j => fixedPair Q L (delays d n j)) (coefficients q)

end YM.Extraction.ComposedMark
#print axioms YM.Extraction.ComposedMark.fixedPair_positive
#print axioms YM.Extraction.ComposedMark.K_contains
