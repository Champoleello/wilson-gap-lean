import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Three separate spatial centre flips cannot all be conjugations of the
same triple in a two-dimensional complex representation. Five distinct
eigenvalues would act on the four-dimensional matrix algebra. -/
noncomputable section
namespace YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
variable {G : Type*} [Group G]

def conjugate (ρ : G →* Mat) (h : G) : Module.End ℂ Mat :=
  (LinearMap.mulRight ℂ (ρ h⁻¹)).comp (LinearMap.mulLeft ℂ (ρ h))

theorem conjugate_apply (ρ : G →* Mat) (h g : G) :
    conjugate ρ h (ρ g) = ρ (h*g*h⁻¹) := by
  change ρ h * ρ g * ρ h⁻¹ = _
  rw [map_mul,map_mul]

theorem matrix_obstruction (ρ : G →* Mat) (z : G) (hz : ρ z = -1)
    (a : Fin 3 → G) :
    ¬ ∀ i : Fin 3, ∃ h : G, ∀ j : Fin 3,
      h * a j * h⁻¹ = (if i = j then z else 1) * a j := by
  intro hall
  choose h he using hall
  let L : Fin 3 → Module.End ℂ Mat := fun i => conjugate ρ (h i)
  let f := L 0 + (2:ℂ) • L 1 + (4:ℂ) • L 2
  let g : Fin 5 → G := ![1,a 0,a 1,a 2,a 0 * a 1]
  let e : Fin 5 → ℂ := ![7,5,3,-1,1]
  have hi : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [e]
  have rep (i j : Fin 3) : L i (ρ (a j)) =
      (if i = j then -ρ (a j) else ρ (a j)) := by
    unfold L
    rw [conjugate_apply,he]
    split <;> simp [hz]
  have rep1 (i : Fin 3) : L i (ρ 1) = ρ 1 := by
    unfold L
    rw [conjugate_apply]; simp
  have rep2 (i : Fin 3) : L i (ρ (a 0 * a 1)) = L i (ρ (a 0)) * L i (ρ (a 1)) := by
    unfold L
    rw [conjugate_apply,conjugate_apply,conjugate_apply,← map_mul]
    congr 1
    simp [mul_assoc]
  have hn (x : G) : ρ x ≠ 0 := by
    intro hzero
    have hh : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel,map_one]
    rw [hzero,zero_mul] at hh
    exact zero_ne_one hh
  have eig (i : Fin 5) : Module.End.HasEigenvector f (e i) (ρ (g i)) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn _⟩
    fin_cases i <;> simp [f,e,g,rep1,rep2,rep, -map_one, -map_mul]
    all_goals try rw [map_mul]
    all_goals module
  have hc := (Module.End.eigenvectors_linearIndependent' f e hi (fun i => ρ (g i)) eig).fintype_card_le_finrank
  norm_num [Mat,Module.finrank_matrix] at hc

#print axioms matrix_obstruction
end YangMills.PurityGap.Center
