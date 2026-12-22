import MixingLoop

/-! Any continuous two-slice observable can be inserted at 0 and P/2.
This identifies the joint law, not just its total mass. -/
noncomputable section
namespace YangMills.PurityGap.Mixing
open MeasureTheory YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {A B F : Kernel X}

def marked (A B F : Kernel X) (n : ℕ) (i : Fin (n+1)) :=
  ∫ f : Fin (n+1) → X, F (f 0) (f i) * walk A n f * B (f (Fin.last n)) (f 0)
    ∂(Measure.pi fun _ => μ)

def opposite (A F : Kernel X) (n : ℕ) :=
  ∫ f : Fin (n+1+n+1) → X, F (f 0) (f ⟨n+1,by omega⟩) *
    (∏ i : Fin (n+1+n+1), A (f i) (f (finRotate _ i))) ∂(Measure.pi fun _ => μ)

omit [T2Space X] in
theorem marked_succ (ha : Regular A) (hb : Regular B) (hf : Regular F)
    (n : ℕ) (i : Fin (n+1)) :
    marked μ A B F (n+1) i.castSucc = marked μ A (convolve μ A B) F n i := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => X) (Fin.last (n+1))).symm
  let ν := Measure.pi (fun _ : Fin (n+1) => μ)
  have he : MeasurePreserving e (μ.prod ν) (Measure.pi fun _ => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) (Fin.last (n+1))).symm
  let f (z : X × (Fin (n+1) → X)) := F (z.2 0) (z.2 i) * walk A n z.2 *
    (A (z.2 (Fin.last n)) z.1 * B z.1 (z.2 0))
  have hc : Continuous f := by
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact pair hf ((continuous_apply _).comp continuous_snd) ((continuous_apply _).comp continuous_snd)
    · exact continuous_finsetProd _ fun _ _ =>
        pair ha ((continuous_apply _).comp continuous_snd) ((continuous_apply _).comp continuous_snd)
    · exact (pair ha ((continuous_apply _).comp continuous_snd) continuous_fst).mul
        (pair hb continuous_fst ((continuous_apply _).comp continuous_snd))
  have hh : marked μ A B F (n+1) i.castSucc = ∫ z, f z ∂(μ.prod ν) := by
    unfold marked
    rw [← he.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    have hl : e z (Fin.last (n+1)) = z.1 :=
      Fin.insertNth_apply_same (α := fun _ => X) _ _ _
    have hi (j : Fin (n+1)) : e z j.castSucc = z.2 j := by
      rw [← Fin.succAbove_last_apply]
      exact Fin.insertNth_apply_succAbove (α := fun _ => X) _ _ _ _
    unfold f walk
    rw [Fin.prod_univ_castSucc,hl,show (0:Fin (n+2)) = (0:Fin (n+1)).castSucc from rfl,hi]
    simp only [Fin.succ_castSucc,Fin.succ_last,hi,hl,mul_assoc]
  rw [hh,integral_prod_symm f (finite_integral (μ.prod ν) hc)]
  apply integral_congr_ae
  filter_upwards with g
  exact integral_const_mul (F (g 0) (g i) * walk A n g) (fun x => A (g (Fin.last n)) x * B x (g 0))

theorem close_last (ha : Regular A) (hb : Regular B) (n : ℕ) :
    closed μ A B (n+1) = ∫ x, convolve μ (power μ A n) B x x ∂μ := by
  induction n generalizing B with
  | zero => rw [closed_succ μ ha hb,closed_zero,power]
  | succ n ih =>
    rw [closed_succ μ ha hb,ih (convolve_regular μ ha hb),
        Center.assoc μ (power_regular μ ha n) ha hb]
    have he := power_add μ ha n 0
    rw [Nat.add_zero] at he
    rw [he,power]

theorem cut (ha : Regular A) (hf : Regular F) (m k j : ℕ) :
    marked μ A (power μ A j) F (m+k) ⟨m,by omega⟩ =
      closed μ A (fun x y => F y x * power μ A (k+j) x y) m := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_add]
    apply integral_congr_ae
    filter_upwards with f
    change F (f 0) (f (Fin.last m)) * walk A m f * power μ A j (f (Fin.last m)) (f 0) = _
    ring
  | succ k ih =>
    rw [Nat.succ_add]
    exact (marked_succ μ ha (power_regular μ ha j) hf (m+k)
      ⟨m,by omega⟩).trans (ih (j+1))

theorem evaluate (ha : Regular A) (hs : ∀ x y, A x y = A y x)
    (hf : Regular F) (n : ℕ) :
    opposite μ A F n = ∫ x, ∫ y, F x y * (power μ A n x y)^2 ∂μ ∂μ := by
  have he : opposite μ A F n = marked μ A A F ((n+1)+n) ⟨n+1,by omega⟩ := by
    unfold opposite
    apply integral_congr_ae
    filter_upwards with f
    rw [Fin.prod_univ_castSucc,finRotate_last,←mul_assoc]
    unfold walk
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    rw [show finRotate _ i.castSucc = i.succ from finRotate_of_lt i.isLt]
  rw [he]
  have ht := cut μ ha hf (n+1) n 0
  rw [Nat.add_zero] at ht
  have hr : Regular (fun x y => F y x * power μ A n x y) :=
    (pair hf continuous_snd continuous_fst).mul (power_regular μ ha n)
  refine ht.trans ((close_last μ ha hr n).trans ?_)
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [power_symm μ ha hs n y x]
  ring

#print axioms marked_succ
#print axioms close_last
#print axioms cut
#print axioms evaluate
end YangMills.PurityGap.Mixing
