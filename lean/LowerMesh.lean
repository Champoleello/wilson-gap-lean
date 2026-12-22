import CofinalRows
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Compactness in the order of quantifiers. If every positive time budget
had cofinal hits, one volume subsequence would work at every positive
budget, even after an arbitrary further volume refinement. -/
noncomputable section
namespace YangMills.PurityGap.Rows
open Filter YM.Extraction
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {R : ℝ → ℕ → ℕ → Prop}

theorem shrinking (mono : ∀ {s t : ℝ}, s ≤ t → ∀ {k p}, R s k p → R t k p)
    (h : ∀ t : ℝ, 0 < t → ∃ᶠ p in atTop, ∃ᶠ k in atTop, R t k p) :
    ∃ u : Sequence, ∀ v : Sequence, ∀ t : ℝ, 0 < t →
      Often ⟨Sequence.full, u.after v⟩ (R t) := by
  let time (i : ℕ) := 1 / ((i:ℝ)+1)
  have he (i j : ℕ) : ∃ p ≥ j, ∃ᶠ k in atTop, R (time i) k p :=
    frequently_atTop.mp (h (time i) (by unfold time; positivity)) j
  choose v hv ha using he
  let f : ℕ → ℕ := Nat.rec (v 0 0) (fun n z => v (n+1) (z+1))
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i => hv (i+1) (f i+1)
  have hb (i : ℕ) : ∃ᶠ k in atTop, R (time i) k (f i) := by
    cases i with
    | zero => exact ha 0 0
    | succ i => exact ha (i+1) (f i+1)
  refine ⟨⟨f,hf⟩,fun w t ht => ?_⟩
  have htend : Tendsto time atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply Eventually.frequently
  filter_upwards [w.cofinal.eventually (htend.eventually (gt_mem_nhds ht))] with i hi
  exact (hb (w i)).mono fun _ hh => mono (le_of_lt hi) hh

/-- If a single selected refinement rules out arbitrarily small budgets,
then a positive lower bound holds in the original nested eventual order. -/
theorem floor_of_selected (mono : ∀ {s t : ℝ}, s ≤ t → ∀ {k p}, R s k p → R t k p)
    (reject : ∀ u : Sequence, ∃ v : Sequence, ∃ t : ℝ, 0 < t ∧
      ¬ Often ⟨Sequence.full,u.after v⟩ (R t)) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop, ¬ R t k p := by
  by_contra! h
  have he (t : ℝ) (ht : 0 < t) : ∃ᶠ p in atTop, ∃ᶠ k in atTop, R t k p := by
    simpa only [not_eventually,not_not] using h t ht
  obtain ⟨u,hu⟩ := shrinking mono he
  obtain ⟨v,t,ht,hv⟩ := reject u
  exact hv (hu v t ht)

#print axioms shrinking
#print axioms floor_of_selected
end YangMills.PurityGap.Rows
