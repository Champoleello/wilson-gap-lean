import PeriodicMin
import CoverExteriorArithmetic

noncomputable section
namespace YM.Extraction.CoverCutover
open Set Lattice ComposedMark PeriodicCut Banks
set_option autoImplicit false
set_option maxHeartbeats 30000
variable {G : Gauge} {a : Axis} (C : Family G)

theorem exact_chronological_fit (N p L d n : ℕ) (q : ℝ)
    (B : Slice.Brick a G (C.side N p))
    (hw : B.width = steps C N L)
    (hD : 2 ≤ (C.S.denominator N).val)
    (hV : 2*(2*L+delays d n 2) < (C.S.period p).val) :
    let W := actualBrick C N p d n q B
    2*W.width+2 ≤ (C.side N p).val ∧ ∃ t : ℕ, 2*W.width+(t+2)=(C.side N p).val := by
  let D := (C.S.denominator N).val
  let V := (C.S.period p).val
  have ht : (C.side N p).val = V*D := rfl
  change _ ∧ ∃ t : ℕ, 2*(actualBrick C N p d n q B).width+(t+2)=(C.side N p).val
  rw [actualBrick_width C N p d n q B,hw,ht]
  exact exterior_arithmetic D V L (delays d n 2) hD hV

/-- Literal pointwise mark and exterior fit, without importing the finite
Gauss trace or imposing any thermodynamic assumptions. -/
theorem pointwise_mark_and_fit (N p L d n : ℕ) (q : ℝ) (Q : Table.PastTest C.book a)
    (hL : strictCap Q L) (H : C.Makes) (hQ : C.sufficient N Q.v)
    (h0 : supported C Q p)
    (hD' : ∀ j : Fin 3, supported C (delayed Q (delays d n j)) p)
    (hR : ∀ j : Fin 3, suitable C.S p (rawTest Q (delays d n j)))
    (hF : ∀ j : Fin 3, suitable C.S p (fixedPair Q L (delays d n j)))
    (B : Slice.Brick a G (C.side N p)) (hw : B.width = steps C N L)
    (hB : stem C Q N p = B.value 0)
    (hD : 2 ≤ (C.S.denominator N).val) (hV : 2*(2*L+delays d n 2) < (C.S.period p).val) :
    let W := actualBrick C N p d n q B
    stem C (K Q L d n q hL) N p = W.value 0 ∧
    2*W.width+2 ≤ (C.side N p).val ∧ ∃ t : ℕ, 2*W.width+(t+2)=(C.side N p).val :=
  ⟨actual_mark C Q L d n q hL H hQ h0 hD' hR hF B hw hB,
    exact_chronological_fit C N p L d n q B hw hD hV⟩

end YM.Extraction.CoverCutover

#print axioms YM.Extraction.CoverCutover.exact_chronological_fit
#print axioms YM.Extraction.CoverCutover.pointwise_mark_and_fit
