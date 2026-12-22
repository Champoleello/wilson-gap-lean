import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace YM.Extraction.CoverCutover

/-- All indices are integers: this is the exact remainder for the second
reflection of a chronological mark, not a physical t₀ or a tuning input. -/
theorem exterior_arithmetic (D V L k : ℕ) (hD : 2 ≤ D) (hV : 2*(2*L+k) < V) :
    2*(D*L+D*L+D*k)+2 ≤ V*D ∧
    ∃ t : ℕ, 2*(D*L+D*L+D*k)+(t+2)=V*D := by
  let W := D*(2*L+k)
  have he : D*L+D*L+D*k = W := by dsimp [W]; ring
  rw [he]
  have hw : 2*W+2 ≤ V*D := calc
    _ ≤ D*(2*(2*L+k)+1) := by
      rw [Nat.mul_add,Nat.mul_one,show D*(2*(2*L+k))=2*W by dsimp [W]; ring]
      exact Nat.add_le_add_left hD _
    _ ≤ D*V := Nat.mul_le_mul_left D (by omega)
    _ = _ := Nat.mul_comm _ _
  exact ⟨hw,V*D-(2*W+2),by omega⟩

end YM.Extraction.CoverCutover

#print axioms YM.Extraction.CoverCutover.exterior_arithmetic
