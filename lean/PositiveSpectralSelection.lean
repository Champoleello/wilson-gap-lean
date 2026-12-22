import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic

noncomputable section
namespace YangMills.PurityGap

variable {ι : Type*} (eig : ι → ℝ)
  (hf : ∀ t > 0, {i | t ≤ eig i}.Finite)

include hf in
theorem existsRemainingPositiveMax (removed : Set ι)
    (hn : ∃ i ∉ removed, 0 < eig i) :
    ∃ i ∉ removed, 0 < eig i ∧ ∀ j ∉ removed, eig j ≤ eig i := by
  obtain ⟨i, hi, hpos⟩ := hn
  let S : Set ι := {j | eig i ≤ eig j ∧ j ∉ removed}
  have hS : S.Finite := (hf (eig i) hpos).subset fun _ hj => hj.1
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image eig hS ⟨i, le_rfl, hi⟩
  refine ⟨k,hk.2,lt_of_lt_of_le hpos hk.1,fun j hj => ?_⟩
  by_cases hh : eig i ≤ eig j
  · exact hmax j ⟨hh,hj⟩
  · exact (le_of_not_ge hh).trans hk.1

def nextPositive (removed : Set ι) : Option ι := by
  classical
  exact if h : ∃ i ∉ removed, 0 < eig i then
    some (existsRemainingPositiveMax eig hf removed h).choose else none

theorem nextPositive_some {removed : Set ι} {i : ι}
    (h : nextPositive eig hf removed = some i) :
    i ∉ removed ∧ 0 < eig i ∧ ∀ j ∉ removed, eig j ≤ eig i := by
  classical
  unfold nextPositive at h
  split at h
  · rename_i hn
    cases h
    exact (existsRemainingPositiveMax eig hf removed hn).choose_spec
  · contradiction

theorem nextPositive_none {removed : Set ι}
    (h : nextPositive eig hf removed = none) :
    ∀ j ∉ removed, eig j ≤ 0 := by
  classical
  unfold nextPositive at h
  split at h
  · contradiction
  · rename_i hn
    exact fun j hj => le_of_not_gt fun hpos => hn ⟨j,hj,hpos⟩

def selectedThrough : ℕ → Set ι
  | 0 => ∅
  | n+1 => selectedThrough n ∪ {i | nextPositive eig hf (selectedThrough n) = some i}

def paddedEigenvalue (n : ℕ) : ℝ :=
  (nextPositive eig hf (selectedThrough eig hf n)).elim 0 eig

theorem paddedEigenvalue_antitone : Antitone (paddedEigenvalue eig hf) := by
  apply antitone_nat_of_succ_le
  intro n
  let S := selectedThrough eig hf n
  let S' := selectedThrough eig hf (n+1)
  have hs : S ⊆ S' := Set.subset_union_left
  change (nextPositive eig hf S').elim 0 eig ≤ (nextPositive eig hf S).elim 0 eig
  cases h : nextPositive eig hf S with
  | none =>
    cases h' : nextPositive eig hf S' with
    | none => exact le_rfl
    | some j =>
      have hj := nextPositive_some eig hf h'
      exact nextPositive_none eig hf h j (fun hmem => hj.1 (hs hmem))
  | some i =>
    have hi := nextPositive_some eig hf h
    cases h' : nextPositive eig hf S' with
    | none => exact hi.2.1.le
    | some j =>
      have hj := nextPositive_some eig hf h'
      exact hi.2.2 j (fun hmem => hj.1 (hs hmem))

theorem selectedThrough_monotone : Monotone (selectedThrough eig hf) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Set.subset_union_left

theorem picks_ne_of_lt {n m : ℕ} (hnm : n < m) {i j : ι}
    (hi : nextPositive eig hf (selectedThrough eig hf n) = some i)
    (hj : nextPositive eig hf (selectedThrough eig hf m) = some j) : i ≠ j := by
  intro heq
  subst j
  have hm : i ∈ selectedThrough eig hf (n+1) := Or.inr hi
  exact (nextPositive_some eig hf hj).1 (selectedThrough_monotone eig hf hnm hm)

theorem everyPositivePicked {i : ι} (hi : 0 < eig i) :
    ∃ n, nextPositive eig hf (selectedThrough eig hf n) = some i := by
  classical
  by_contra hn
  push Not at hn
  have hnot (n : ℕ) : i ∉ selectedThrough eig hf n := by
    induction n with
    | zero => simp [selectedThrough]
    | succ n ih =>
      intro h
      exact h.elim ih (hn n)
  have pick (n : ℕ) : ∃ j, nextPositive eig hf (selectedThrough eig hf n) = some j ∧
      eig i ≤ eig j := by
    cases h : nextPositive eig hf (selectedThrough eig hf n) with
    | none => exact (not_le_of_gt hi (nextPositive_none eig hf h i (hnot n))).elim
    | some j => exact ⟨j,rfl,(nextPositive_some eig hf h).2.2 i (hnot n)⟩
  let f : ℕ → {j | eig i ≤ eig j} := fun n => ⟨(pick n).choose, (pick n).choose_spec.2⟩
  have hf' : Function.Injective f := by
    intro n m h
    have heq : (pick n).choose = (pick m).choose := congrArg Subtype.val h
    rcases lt_trichotomy n m with hlt | he | hgt
    · exact (picks_ne_of_lt eig hf hlt (pick n).choose_spec.1 (pick m).choose_spec.1 heq).elim
    · exact he
    · exact (picks_ne_of_lt eig hf hgt (pick m).choose_spec.1 (pick n).choose_spec.1 heq.symm).elim
  letI : Finite {j | eig i ≤ eig j} := Set.finite_coe_iff.mpr (hf (eig i) hi)
  letI : Finite ℕ := Finite.of_injective f hf'
  exact not_finite ℕ

end YangMills.PurityGap
#print axioms YangMills.PurityGap.existsRemainingPositiveMax
#print axioms YangMills.PurityGap.nextPositive_some
#print axioms YangMills.PurityGap.nextPositive_none
#print axioms YangMills.PurityGap.paddedEigenvalue_antitone

#print axioms YangMills.PurityGap.picks_ne_of_lt
#print axioms YangMills.PurityGap.everyPositivePicked
