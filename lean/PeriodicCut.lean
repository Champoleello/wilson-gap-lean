import FixedMarkTest
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
namespace YM.Extraction.PeriodicCut
open Set Function Lattice ComposedMark MovingTest Slice.Time
open scoped BigOperators
set_option autoImplicit false
variable {G : Gauge} (C : Family G) {a : Axis} {N p m : ℕ}

private def reduction (u : Fin m → Cover) : Fin m → Site (C.side N p) :=
  fun i => wrap _ (u i)

private def cutRep (r : Fin m → Site (C.side N p)) : Fin m → Cover :=
  fun i => lift (r i)

private theorem retract (r : Fin m → Site (C.side N p)) :
    reduction C (cutRep C r) = r := by
  funext i
  exact wrap_lift (r i)

private theorem is_centered (u : Fin m → Cover) (h : Order.grid C N u ∈ Inside C.S p m) :
    cutRep C (reduction (N := N) (p := p) C u) = u := by
  funext i
  apply lift_eq_iff.mpr
  refine ⟨rfl, fun b => ?_⟩
  have H := h i b
  change -(C.S.radius p) < C.S.a N * (u i b : ℝ) ∧
    C.S.a N * (u i b : ℝ) < C.S.radius p at H
  rw [Schedule.radius, ← C.S.span_side N p] at H
  have hc : 0 < C.S.a N := C.S.a_pos N
  constructor
  · have hh : C.S.a N * (-(C.side N p).val : ℝ) < C.S.a N * (2*(u i b : ℝ)) := by linarith [H.1]
    exact_mod_cast (mul_lt_mul_iff_right₀ hc).1 hh
  · have hh : C.S.a N * (2*(u i b : ℝ)) < C.S.a N * ((C.side N p).val : ℝ) := by linarith [H.2]
    exact_mod_cast ((mul_lt_mul_iff_right₀ hc).1 hh).le

def contract (t : Test m) (F : (Fin m → Site (C.side N p)) → ℂ) : ℂ :=
  ∑ r, t (Order.cells C N p r) * F r

/-- Eliminate a periodic cut by summing on the integer cover. Nonzero terms
    are supported on the finite range of the canonical cutRep. -/
theorem periodize (t : Test m) (F : (Fin m → Site (C.side N p)) → ℂ)
    (ht : suitable C.S p t) :
    contract C t F =
      ∑ᶠ u : Fin m → Cover, t (Order.grid C N u) * F (reduction C u) := by
  classical
  let f (u : Fin m → Cover) := t (Order.grid C N u) * F (reduction C u)
  have he : Injective (cutRep (N := N) (p := p) (m := m) C) :=
    (show LeftInverse (reduction (N := N) (p := p) C) (cutRep C) from retract C).injective
  have hf : Function.support f ⊆ Set.range (cutRep (N := N) (p := p) C) := by
    intro u hu
    have hu' : t (Order.grid C N u) ≠ 0 := fun h => hu (by simp [f,h])
    exact ⟨reduction C u, is_centered C u (ht (subset_closure hu'))⟩
  let e : (Fin m → Site (C.side N p)) ↪ (Fin m → Cover) := ⟨cutRep C, he⟩
  let S : Finset (Fin m → Cover) := Finset.univ.map e
  have hS : Function.support f ⊆ ↑S := by
    intro x hx
    obtain ⟨r, hr⟩ := hf hx
    exact Finset.mem_map.mpr ⟨r, Finset.mem_univ _, hr⟩
  change contract C t F = finsum f
  rw [finsum_eq_finsetSum_of_support_subset f hS]
  change contract C t F = ∑ x ∈ Finset.univ.map e, f x
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change t (Order.cells C N p r) * F r = t (Order.grid C N (cutRep C r)) * F (reduction C (cutRep C r))
  rw [retract]
  rfl

private def coverMove (a : Axis) (k : ℤ) (m : ℕ) :
    (Fin m → Cover) ≃ (Fin m → Cover) :=
  Equiv.addRight (fun _ => k • (Lattice.step a : Cover))

private theorem gridMove (a : Axis) (k : ℤ) (u : Fin m → Cover) :
    Order.grid C N (coverMove a k m u) = shift a (C.S.a N * k) (Order.grid C N u) := by
  ext i b
  rw [shift_at, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change C.S.a N * ((coverMove a k m u i b : ℤ) : ℝ) =
    C.S.a N * (u i b : ℝ) + (C.S.a N * (k:ℝ)) * (basis a b)
  by_cases h : b = a
  · subst b
    simp [coverMove, Lattice.step_apply]
    ring
  · simp [coverMove, Lattice.step_apply, h]

private theorem reductionMove (a : Axis) (k : ℤ) (u : Fin m → Cover) :
    reduction (N := N) (p := p) C (coverMove a k m u) =
      fun i => reduction C u i + offset a (k : Per (C.side N p)) := by
  funext i b
  by_cases h : b = a
  · subst b
    simp [reduction, coverMove, Lattice.step_apply, Lattice.wrap, offset]
  · simp [reduction, coverMove, Lattice.step_apply, Lattice.wrap, offset, h]

/-- A direct change of variables on the cover (not a translation formula for
    centered cells). The two cuts only need to contain their own support. -/
theorem contract_move (a : Axis) (k : ℤ) (t : Test m)
    (F : (Fin m → Site (C.side N p)) → ℂ) (ht : suitable C.S p t)
    (hs : suitable C.S p (shiftTest t a (C.S.a N*k))) :
    contract C (shiftTest t a (C.S.a N*k)) F =
    contract C t (fun r => F (fun i => r i + offset a (k : Per (C.side N p)))) := by
  rw [periodize C _ _ hs, periodize C _ _ ht]
  symm
  refine finsum_eq_of_bijective (coverMove a k m) (coverMove a k m).bijective ?_
  intro u
  rw [gridMove, reductionMove, shiftTest_apply]
  rw [show shift a (-(C.S.a N * (k:ℝ))) (shift a (C.S.a N * (k:ℝ)) (Order.grid C N u)) =
    Order.grid C N u by simpa only [neg_neg] using shift_inv a (-(C.S.a N * (k:ℝ))) (Order.grid C N u)]

#print axioms periodize
#print axioms contract_move
end YM.Extraction.PeriodicCut
