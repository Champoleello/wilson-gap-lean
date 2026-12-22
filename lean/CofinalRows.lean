import YM.Extraction.Orders

/-! The order is volume outside, cutoff inside. The inner witness may depend
on the fixed volume and on any required lower cutoff. -/
namespace YangMills.PurityGap.Rows
open Filter YM.Extraction
set_option autoImplicit false

def Often (f : Order) (R : ℕ → ℕ → Prop) : Prop :=
  ∃ᶠ i in atTop, ∃ᶠ j in atTop, R (f.mesh j) (f.per i)

theorem meet {f : Order} {R S : ℕ → ℕ → Prop} (h : Often f R) (he : f.late S) :
    ∃ k p, R k p ∧ S k p := by
  obtain ⟨i,hi,hi'⟩ := (h.and_eventually he).exists
  obtain ⟨j,hj⟩ := (hi.and_eventually hi').exists
  exact ⟨_,_,hj⟩

theorem sequence_of_frequent {A : ℕ → Prop} (h : ∃ᶠ p in atTop, A p) :
    ∃ u : Sequence, ∀ i, A (u i) := by
  choose v hv ha using frequently_atTop.mp h
  let j : ℕ → ℕ := Nat.rec (v 0) (fun _ z => v (z+1))
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun i => hv (j i + 1)
  refine ⟨⟨j,hj⟩, ?_⟩
  intro i
  cases i with
  | zero => exact ha 0
  | succ k => exact ha (j k + 1)

theorem selectVolumes {R : ℕ → ℕ → Prop} (h : ∃ᶠ p in atTop, ∃ᶠ k in atTop, R k p) :
    ∃ u : Sequence, ∀ v : Sequence, Often ⟨Sequence.full, u.after v⟩ R := by
  obtain ⟨u,hu⟩ := sequence_of_frequent h
  exact ⟨u, fun v => (Eventually.of_forall fun i => hu (v i)).frequently⟩

/-- Logical control only. A relation with arbitrarily late hits in each row
can miss a tail in every row. No claim about Wilson partition functions. -/
theorem often_not_late :
    Often Order.full (fun k _ => k % 2 = 0) ∧
    ¬ Order.full.late (fun k _ => k % 2 = 0) := by
  constructor
  · apply (Eventually.of_forall (fun _ => ?_)).frequently
    exact frequently_atTop.mpr fun k => ⟨2*k,by omega,by
      change 2*k%2 = 0; omega⟩
  · intro h
    obtain ⟨_,hi⟩ := h.exists
    obtain ⟨k,hk⟩ := eventually_atTop.1 hi
    have hh := hk (2*k+1) (by omega)
    change (2*k+1)%2 = 0 at hh
    omega

/-- One successful cutoff per volume, even an unbounded diagonal, is insufficient. -/
theorem diagonal_not_often : ¬ Often Order.full (fun k p => k = p) := by
  intro h
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,hj,hij⟩ := frequently_atTop.mp hi (i+1)
  change j = i at hij
  omega

#print axioms meet
#print axioms selectVolumes
#print axioms often_not_late
#print axioms diagonal_not_often
end YangMills.PurityGap.Rows
