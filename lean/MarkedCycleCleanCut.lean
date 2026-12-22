import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace YangMills.PurityGap

/-- Exact cyclic cut, before integration. No support constraint outside the
two clean bonds is required. -/
theorem markedCycleTwoCleanCut {X : Type*} {R : Type*} [CommMonoid R]
    {M : ℕ} (K : ZMod M → X → X → R) (J : X → X → R)
    (c : ZMod M) (hneq : c + 1 ≠ c)
    (hc : K c = J) (hc1 : K (c+1) = J) (x : ZMod M → X)
    [NeZero M] :
    (∏ t : ZMod M, K t (x t) (x (t+1))) =
      (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (x t) (x (t+1))) *
        (J (x c) (x (c+1)) * J (x (c+1)) (x (c+1+1))) := by
  classical
  let f : ZMod M → R := fun t => K t (x t) (x (t+1))
  have h₁ := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ c)
  have h₂ := Finset.prod_erase_mul (Finset.univ.erase c) f
    (Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ (c+1)⟩)
  change (∏ t, f t) = _
  rw [← h₁, ← h₂]
  simp only [f, hc, hc1]
  ac_rfl

/-- The retained marked factors do not read the single interior slice of
the two clean ribbons. This justifies removing that variable by Fubini. -/
theorem markedCycleRestIgnoresInterior {X : Type*} {R : Type*} [CommMonoid R]
    {M : ℕ} [NeZero M] (K : ZMod M → X → X → R) (c : ZMod M)
    (x x' : ZMod M → X) (hx : ∀ t ≠ c+1, x t = x' t) :
    (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (x t) (x (t+1))) =
    (∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (x' t) (x' (t+1))) := by
  classical
  apply Finset.prod_congr rfl
  intro t ht
  have h₁ : t ≠ c+1 := (Finset.mem_erase.mp ht).1
  have h₂ : t ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  rw [hx t h₁, hx (t+1) (fun he => h₂ (add_right_cancel he))]

#print axioms markedCycleTwoCleanCut
#print axioms markedCycleRestIgnoresInterior
end YangMills.PurityGap
