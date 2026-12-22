import CenterConvolution
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Exact cutting and reassembly of a periodic chain, with probability
product measure on its sites. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def walk (A : Kernel X) (n : ℕ) (f : Fin (n+1) → X) : ℝ :=
  ∏ i : Fin n, A (f i.castSucc) (f i.succ)
def closed (A B : Kernel X) (n : ℕ) :=
  ∫ f : Fin (n+1) → X, walk A n f * B (f (Fin.last n)) (f 0) ∂(Measure.pi fun _ => μ)
def loop (A : Kernel X) (M : ℕ) :=
  ∫ f : Fin M → X, (∏ i : Fin M, A (f i) (f (finRotate M i))) ∂(Measure.pi fun _ => μ)
def squareMass (A : Kernel X) :=
  ∫ x, ∫ y, (A x y)^2 ∂μ ∂μ

variable {A B : Kernel X}

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [T2Space X] [IsProbabilityMeasure μ] in
theorem loop_closed (A : Kernel X) (n : ℕ) : loop μ A (n+1) = closed μ A A n := by
  apply integral_congr_ae
  filter_upwards with f
  rw [Fin.prod_univ_castSucc,finRotate_last]
  unfold walk
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [T2Space X] [IsProbabilityMeasure μ] in
theorem closed_zero (A B : Kernel X) : closed μ A B 0 = ∫ x, B x x ∂μ := by
  have hp := measurePreserving_piUnique (fun _ : Fin 1 => μ)
  rw [← hp.integral_comp' (fun x => B x x)]
  apply integral_congr_ae
  filter_upwards with f
  change walk A 0 f * B (f (Fin.last 0)) (f 0) = B (f default) (f default)
  simp [walk,Subsingleton.elim (default : Fin 1) 0]

theorem closed_succ (ha : Regular A) (hb : Regular B) (n : ℕ) :
    closed μ A B (n+1) = closed μ A (convolve μ A B) n := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => X) (Fin.last (n+1))).symm
  let ν := Measure.pi (fun _ : Fin (n+1) => μ)
  have he : MeasurePreserving e (μ.prod ν) (Measure.pi fun _ => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) (Fin.last (n+1))).symm
  let f (z : X × (Fin (n+1) → X)) := walk A n z.2 *
    (A (z.2 (Fin.last n)) z.1 * B z.1 (z.2 0))
  have hf : Continuous f := by
    apply Continuous.mul
    · exact continuous_finsetProd _ fun i _ =>
        pair ha ((continuous_apply _).comp continuous_snd) ((continuous_apply _).comp continuous_snd)
    · exact (pair ha ((continuous_apply _).comp continuous_snd) continuous_fst).mul
        (pair hb continuous_fst ((continuous_apply _).comp continuous_snd))
  have hc : closed μ A B (n+1) = ∫ z, f z ∂(μ.prod ν) := by
    unfold closed
    rw [← he.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    have hl : e z (Fin.last (n+1)) = z.1 :=
      Fin.insertNth_apply_same (α := fun _ => X) _ _ _
    have hi (i : Fin (n+1)) : e z i.castSucc = z.2 i := by
      rw [← Fin.succAbove_last_apply]
      exact Fin.insertNth_apply_succAbove (α := fun _ => X) _ _ _ _
    unfold f walk
    rw [Fin.prod_univ_castSucc,hl,show (0:Fin (n+2)) = (0:Fin (n+1)).castSucc from rfl,hi]
    simp only [Fin.succ_castSucc,Fin.succ_last,hi,hl,mul_assoc]
  rw [hc,integral_prod_symm f (finite_integral (μ.prod ν) hf)]
  apply integral_congr_ae
  filter_upwards with g
  exact integral_const_mul (walk A n g) (fun x => A (g (Fin.last n)) x * B x (g 0))

theorem loop_power (ha : Regular A) (n : ℕ) :
    loop μ A (n+1) = ∫ x, power μ A n x x ∂μ := by
  have aux (k j : ℕ) : closed μ A (power μ A j) k = ∫ x, power μ A (k+j) x x ∂μ := by
    induction k generalizing j with
    | zero => rw [closed_zero,Nat.zero_add]
    | succ k ih =>
      rw [closed_succ μ ha (power_regular μ ha j),Nat.succ_add]
      exact ih (j+1)
  rw [loop_closed]
  exact aux n 0

theorem loop_even (ha : Regular A) (hs : ∀ x y, A x y = A y x) (n : ℕ) :
    loop μ A (2*(n+1)) = squareMass μ (power μ A n) := by
  rw [show 2*(n+1)=n+n+1+1 by omega,loop_power μ ha,power_add μ ha]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [power_symm μ ha hs n y x,pow_two]

#print axioms closed_succ
#print axioms loop_power
#print axioms loop_even
end YangMills.PurityGap.Center
