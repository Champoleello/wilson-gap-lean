import FixedMarkTest
import MovingPairLimit

noncomputable section
namespace YM.Extraction.ComposedMark
open Set Filter Function Lattice MeasureTheory Table.Pairing Word MovingTest Wilson
open YM.Slice.Time Banks
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 50000
variable {G : Gauge} (C : Family G) {a : Axis} {n N p : ℕ}

theorem smear_push (k : ℤ) (H : C.Makes) (v : Fin n → C.book.Token)
    (hv : C.sufficient N v) (t : Test n)
    (ht : suitable C.S p t) (hs : suitable C.S p (shiftTest t a (C.S.a N*k))) :
    Order.smears C N p v (shiftTest t a (C.S.a N*k)) = Order.smears C N p v t := by
  classical
  unfold Order.smears
  congr 1
  rw [← Equiv.sum_comp (sitePush C a k N p)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [exact_reindex C a k t ht hs r]
  rw [show C.numeric N p v (sitePush C a k N p r) = C.numeric N p v r from C.anchored H v hv _ r]

def integerSteps (N t : ℕ) : ℕ := (C.S.denominator N).val*t

lemma exactClock (N t : ℕ) : C.S.a N * ((integerSteps C N t : ℕ) : ℤ) = (t:ℝ) := by
  push_cast
  exact physical_steps C N t

/-- All named test guards are literal support-box conditions on fixed tests. -/
structure Fits (Q : Table.PastTest C.book a) (p L d n : ℕ) : Prop where
  base : supported C Q p
  delayed : ∀ j : Fin 3, supported C (ComposedMark.delayed Q (delays d n j)) p
  raw : ∀ j : Fin 3, suitable C.S p (rawTest Q (delays d n j))
  pushed : ∀ j : Fin 3, suitable C.S p (fixedPair Q L (delays d n j))

theorem mark_supported (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (hf : Fits C Q p L d n) : supported C (K Q L d n q hL) p := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (K_contains Q L d n q hL hx)
  exact hf.pushed j hj

private theorem scalarTape {α : Type*} [Fintype α] (A : ℂ)
    (X : α → Fin 3 → ℂ) (Y : α → ℂ) (c : Fin 3 → ℂ) :
    A * (∑ r, (∑ j, c j * X r j) * Y r) =
      ∑ j, c j * (A * ∑ r, X r j * Y r) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem fixedMean_is_threeReads (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (hf : Fits C Q p L d n) (H : C.Makes)
    (ht : C.sufficient N (tied Q.v Q.v a)) :
    Order.smears C N p (K Q L d n q hL).v (K Q L d n q hL).f =
      ∑ j : Fin 3, coefficients q j * pairedRead C N p Q (delayed Q (delays d n j)) := by
  classical
  have eq j := smear_push C (a := a) (N := N) (p := p) (integerSteps C N L) H (tied Q.v Q.v a) ht
    (rawTest Q (delays d n j)) (hf.raw j)
  simp_rw [exactClock] at eq
  have each (j : Fin 3) : Order.smears C N p (tied Q.v Q.v a) (fixedPair Q L (delays d n j)) =
      pairedRead C N p Q (delayed Q (delays d n j)) := eq j (hf.pushed j)
  simp_rw [← each]
  let T : Test (Q.n+Q.n) := (K Q L d n q hL).f
  let V := tied Q.v Q.v a
  have ht' (x : Points (Q.n+Q.n)) : T x = ∑ j, coefficients q j * fixedPair Q L (delays d n j) x :=
    K_apply Q L d n q hL x
  change Order.smears C N p V T = _
  unfold Order.smears
  simp only [ht']
  apply scalarTape

end YM.Extraction.ComposedMark
#print axioms YM.Extraction.ComposedMark.smear_push
#print axioms YM.Extraction.ComposedMark.fixedMean_is_threeReads
