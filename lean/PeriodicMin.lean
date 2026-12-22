import PeriodicCut
import DoubleStemPointwise
import YM.Slice.Resident
import NativeOpenStencil
import MovingPairLimit

noncomputable section
open scoped Matrix.Norms.Frobenius
namespace YM.Slice.Time
open Lattice Wilson Cells MeasureTheory Measure Function
variable {n : Side} {G : Gauge}

/-- Arbitrary placement; unlike the midpoint variant, the mirrored slab generally
starts at a different residue. The edge coordinate carries the minus-one through
the pinned `opposite` map. No strict-fit claim is needed for this modular identity. -/
private theorem cover_crop_pull_exact (C : Cut n) (t : Per n) (m : ℕ) (U : Config G n) :
    crop C.pos t m (leaves C.pos (C.pullC G U)) =
      reverseF (crop C.pos (level C t - ((m+1:ℕ):Per n)) m (leaves C.pos U)) := by
  let M := leaves C.pos U
  have ht : U=chain C.pos (leaves C.pos U) := ((slice C.pos).left_inv _).symm
  have hx : leaves C.pos (C.pullC G U) = opposite C M := by
    conv_lhs => rw [ht,mirrors]
    exact (slice C.pos).apply_symm_apply _
  rw [hx]; change _ = reverseF (crop _ _ _ M)
  apply Prod.ext
  · funext i
    have hi : i.val ≤ m+1 := by omega
    simp [crop,opposite,reverseF,level,Nat.cast_sub hi]
    congr 2; ring
  · funext i
    have hi : i.val ≤ m := by omega
    simp [crop,opposite,reverseF,level,Nat.cast_sub hi]
    congr 3; ring

private theorem cover_brick_reflection_actual (C : Cut n) (B : Brick C.pos G n)
    (t : Per n) (U : Config G n) :
    star (B.value t (C.pullC G U)) = B.reflect.value (level C t - (B.width:Per n)) U := by
  unfold Brick.value; rw [cover_crop_pull_exact]; rfl

theorem cover_zero_site_reflection (C : Cut n) (hsite : C.kind = .site) (hzero : C.baseLine=0)
    (B : Brick C.pos G n) (U : Config G n) :
    star (B.value 0 (C.pullC G U)) = B.reflect.value (-(B.width:Per n)) U := by
  rw [cover_brick_reflection_actual]; simp [level,hsite,hzero,Kind.shift]

end YM.Slice.Time

noncomputable section
namespace YM.Extraction.PeriodicCut
open Set Function Lattice ComposedMark MovingTest Slice.Time Slice.OpenConcat Table.Pairing Banks Word Wilson
open scoped BigOperators Matrix.Norms.Frobenius
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {G : Gauge} (C : Family G) {a : Axis} {N p m : ℕ}

private def field (v : Fin m → C.book.Token) (t : Test m) (U : Config G (C.side N p)) : ℂ :=
  ∑ r : Fin m → Site (C.side N p),
    (((C.S.a N:ℂ)^(4*m)) * t (Order.cells C N p r)) * ∏ j, C.seen (v j) (r j) U

private theorem field_as_contract (v : Fin m → C.book.Token) (t : Test m)
    (U : Config G (C.side N p)) :
    field C v t U = ((C.S.a N:ℂ)^(4*m)) *
      contract C t (fun r => ∏ i, C.seen (v i) (r i) U) := by
  unfold field contract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc]

def steps (N L : ℕ) : ℕ := (C.S.denominator N).val * L
private theorem clock (N L : ℕ) : C.S.a N * ((steps C N L : ℕ) : ℤ) = L := by
  push_cast
  exact physical_steps C N L

-- Translation was performed on the cover, followed by periodic reduction of
-- the insertions, so this statement does not call exact_reindex.
private theorem field_move (L : ℕ) (v : Fin m → C.book.Token) (t : Test m)
    (hs : suitable C.S p t) (ht : suitable C.S p (shiftTest t a L))
    (U : Config G (C.side N p)) :
    field C v (shiftTest t a L) U =
      field C v t (translate (offset a (steps C N L : Per (C.side N p))) U) := by
  rw [field_as_contract, field_as_contract]
  have h := contract_move C a (steps C N L) t (fun r => ∏ i, C.seen (v i) (r i) U) hs
  rw [clock] at h
  refine congrArg (fun z : ℂ => ((C.S.a N:ℂ)^(4*m)) * z) ((h ht).trans ?_)
  refine congrArg (contract C t) (funext fun r => ?_)
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Family.seen, Int.cast_natCast] using
    (C.translation (r i) (offset a (steps C N L : Per (C.side N p))) (v i).2 U).symm

def tape (N d n : ℕ) (j : Fin 3) : ℕ := steps C N (delays d n j)
theorem tape_cap (N d n : ℕ) (j : Fin 3) : tape C N d n j ≤ tape C N d n 2 := by
  unfold tape steps delays
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add_left (by have := j.isLt; omega) _

def actualBrick (N p d n : ℕ) (q : ℝ) (B : Slice.Brick a G (C.side N p)) :
    Slice.Brick a G (C.side N p) :=
  stencil B (tape C N d n) (tape C N d n 2) (tape_cap C N d n) (coefficients q)

theorem actualBrick_width (N p d n : ℕ) (q : ℝ) (B : Slice.Brick a G (C.side N p)) :
    (actualBrick C N p d n q B).width = B.width+B.width+tape C N d n 2 := by
  have hp := B.width_pos
  change B.width+B.width+tape C N d n 2-1+1 = _
  omega

/-- Exact brick match with the sparse vacuum convention: (n+j)*(d*D),
    with weights cast from real. Proofs of the common cap do not affect it. -/
theorem actualBrick_sparse (N p d n : ℕ) (q : ℝ) (B : Slice.Brick a G (C.side N p))
    (h : ∀ j : Fin 3, (n+j.val)*(d*(C.S.denominator N).val) ≤
      (n+2)*(d*(C.S.denominator N).val)) :
    actualBrick C N p d n q B =
      stencil B (fun j : Fin 3 => (n+j.val)*(d*(C.S.denominator N).val))
        ((n+2)*(d*(C.S.denominator N).val)) h
        (fun j : Fin 3 => (((![q,-(1+q),1] : Fin 3 → ℝ) j) : ℂ)) := by
  have hk : tape C N d n = fun j : Fin 3 => (n+j.val)*(d*(C.S.denominator N).val) := by
    funext j
    simp only [tape,steps,delays]
    ac_rfl
  have hc : tape C N d n 2 = (n+2)*(d*(C.S.denominator N).val) := by rw [hk]; rfl
  have hq : coefficients q = fun j : Fin 3 => (((![q,-(1+q),1] : Fin 3 → ℝ) j) : ℂ) := by
    funext j
    fin_cases j <;> simp [coefficients]
  have congr_stencil (k k' : Fin 3 → ℕ) (cap cap' : ℕ)
      (hk : k=k') (hc : cap=cap') (h₁ : ∀ j, k j ≤ cap) (h₂ : ∀ j, k' j ≤ cap')
      (c c' : Fin 3 → ℂ) (hh : c=c') : stencil B k cap h₁ c = stencil B k' cap' h₂ c' := by
    subst k'
    subst cap'
    subst c'
    rfl
  exact congr_stencil _ _ _ _ hk hc _ _ _ _ hq

-- Geometry consists only of fitting the named tests within one cut. The
-- equality is proved below, not assumed in the form of moment data.
theorem actual_mark (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (H : C.Makes) (hQ : C.sufficient N Q.v)
    (h0 : supported C Q p)
    (hD : ∀ j : Fin 3, supported C (delayed Q (delays d n j)) p)
    (hR : ∀ j : Fin 3, suitable C.S p (rawTest Q (delays d n j)))
    (hF : ∀ j : Fin 3, suitable C.S p (fixedPair Q L (delays d n j)))
    (B : Slice.Brick a G (C.side N p))
    (hw : B.width = steps C N L) (hB : stem C Q N p = B.value 0) :
    stem C (K Q L d n q hL) N p = (actualBrick C N p d n q B).value 0 := by
  funext U
  rw [actualBrick, stencil_value]
  change field C (tied Q.v Q.v a) (K Q L d n q hL).f U = _
  have split : field C (tied Q.v Q.v a) (K Q L d n q hL).f U =
      ∑ j : Fin 3, coefficients q j * field C (tied Q.v Q.v a) (fixedPair Q L (delays d n j)) U := by
    have hk (r : Fin (Q.n+Q.n) → Site (C.side N p)) :
        ((K Q L d n q hL).f : Test (Q.n+Q.n)) (Order.cells C N p r) =
          ∑ i, coefficients q i * fixedPair Q L (delays d n i) (Order.cells C N p r) :=
      K_apply Q L d n q hL (Order.cells C N p r)
    change (∑ r : Fin (Q.n+Q.n) → Site (C.side N p),
        ((C.S.a N:ℂ)^(4*(Q.n+Q.n))) *
        ((K Q L d n q hL).f : Test (Q.n+Q.n)) (Order.cells C N p r) *
        (∏ i, C.seen (tied Q.v Q.v a i) (r i) U)) = _
    simp only [hk,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold field
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [split]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let V := delayed Q (delays d n j)
  let A := translate (offset a (steps C N L : Per (C.side N p))) U
  have v_read (X : Config G (C.side N p)) :
      stem C V N p X = B.value (tape C N d n j : Per (C.side N p)) X := by
    have Hs := field_move (a := a) C (delays d n j) Q.v Q.f h0 (hD j) X
    change stem C V N p X = stem C Q N p (translate (offset a (tape C N d n j : Per (C.side N p))) X) at Hs
    simpa only [hB,translation,zero_add] using Hs
  have r_read : field C (tied Q.v Q.v a) (fixedPair Q L (delays d n j)) U =
      ∑ r, doubledIntegrand C Q V N p r A :=
    field_move C L _ (rawTest Q (delays d n j)) (hR j) (hF j) U
  rw [r_read, doubledIntegrand_sum_pointwise C Q V H hQ h0, v_read, hB]
  rw [cover_zero_site_reflection (plane C N p a) rfl rfl]
  dsimp only [A]
  simp only [translation]
  change B.reflect.value (-(B.width:Per (C.side N p)))
      (translate (offset a (steps C N L : Per (C.side N p))) U) *
      B.value ((tape C N d n j : Per (C.side N p)) + (steps C N L : Per (C.side N p))) U = _
  rw [translation B.reflect]
  change B.reflect.value (-(B.width:Per (C.side N p)) + (steps C N L : Per (C.side N p))) U *
    B.value ((tape C N d n j : Per (C.side N p)) + (steps C N L : Per (C.side N p))) U = _
  rw [← hw,neg_add_cancel,zero_add,add_comm (tape C N d n j : Per (C.side N p))]

/-- The averaged version needs only anchoredness of the same torus law.
    This does not substitute for actual_mark when the contact Gram is needed. -/
theorem smear_move (L : ℕ) (H : C.Makes) (v : Fin m → C.book.Token)
    (hv : C.sufficient N v) (t : Test m) (hs : suitable C.S p t)
    (ht : suitable C.S p (shiftTest t a L)) :
    Order.smears C N p v (shiftTest t a L) = Order.smears C N p v t := by
  change ((C.S.a N:ℂ)^(4*m)) * contract C (shiftTest t a L) (C.numeric N p v) =
    ((C.S.a N:ℂ)^(4*m)) * contract C t (C.numeric N p v)
  have he := contract_move C a (steps C N L) t (C.numeric N p v) hs
  rw [clock] at he
  refine congrArg (fun z : ℂ => ((C.S.a N:ℂ)^(4*m)) * z) ((he ht).trans ?_)
  refine congrArg (contract C t) (funext fun r => ?_)
  simpa only [Int.cast_natCast] using
    C.anchored H v hv (offset a (steps C N L : Per (C.side N p))) r

theorem actual_mean (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (H : C.Makes)
    (hK : C.sufficient N (tied Q.v Q.v a))
    (hR : ∀ j : Fin 3, suitable C.S p (rawTest Q (delays d n j)))
    (hF : ∀ j : Fin 3, suitable C.S p (fixedPair Q L (delays d n j))) :
    Order.smears C N p (K Q L d n q hL).v (K Q L d n q hL).f =
      ∑ j : Fin 3, coefficients q j * pairedRead C N p Q (delayed Q (delays d n j)) := by
  classical
  have he (j : Fin 3) : Order.smears C N p (tied Q.v Q.v a) (fixedPair Q L (delays d n j)) =
      pairedRead C N p Q (delayed Q (delays d n j)) :=
    smear_move C L H (tied Q.v Q.v a) hK _ (hR j) (hF j)
  have hk (r : Fin (Q.n+Q.n) → Site (C.side N p)) :
      ((K Q L d n q hL).f : Test (Q.n+Q.n)) (Order.cells C N p r) =
        ∑ i, coefficients q i * fixedPair Q L (delays d n i) (Order.cells C N p r) :=
    K_apply Q L d n q hL (Order.cells C N p r)
  calc
    _ = ∑ j : Fin 3, coefficients q j * Order.smears C N p (tied Q.v Q.v a)
        (fixedPair Q L (delays d n j)) := by
      change ((C.S.a N:ℂ)^(4*(Q.n+Q.n))) * (∑ r,
        ((K Q L d n q hL).f : Test (Q.n+Q.n)) (Order.cells C N p r) *
        (C.numeric N p (tied Q.v Q.v a) r)) = _
      simp only [hk,Finset.sum_mul]
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold Order.smears
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by simp only [he]

#print axioms actual_mean
#print axioms smear_move

#print axioms actualBrick_sparse
#print axioms actual_mark
end YM.Extraction.PeriodicCut
