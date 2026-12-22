import PurityGapWilsonOperatorTruncV2

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace YangMills.PurityGap

theorem zmod_finRotate (M : ℕ) [NeZero M] (t : Fin M) :
    ZMod.finEquiv M (finRotate M t) = ZMod.finEquiv M t + 1 := by
  rw [← map_one (ZMod.finEquiv M), ← map_add]
  congr 1
  cases M with
  | zero => exact Fin.elim0 t
  | succ n =>
    by_cases h : t = Fin.last n
    · subst t
      rw [finRotate_last]
      apply Fin.ext
      simp [Fin.val_add_one]
    · obtain ⟨t,ht⟩ := t
      have hh : t < n := by
        by_contra! htn
        apply h
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ ht) htn
      rw [finRotate_of_lt hh]
      apply Fin.ext
      rw [Fin.val_add_one, if_neg h]

theorem cycleZMod_eq_cycleFin {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (M : ℕ) [NeZero M] (K : X → X → ℝ) :
    (∫ x : ZMod M → X, (∏ t, K (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
      ∫ x : Fin M → X, (∏ t, K (x t) (x (finRotate M t))) ∂Measure.pi (fun _ => μ) := by
  let e := (ZMod.finEquiv M).toEquiv
  let me := MeasurableEquiv.piCongrLeft (fun _ : Fin M => X) e.symm
  have hm : MeasurePreserving me (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin M => μ) e.symm
  rw [← hm.integral_comp' (fun x : Fin M → X => ∏ t, K (x t) (x (finRotate M t)))]
  apply integral_congr_ae
  filter_upwards with x
  have hh (t : Fin M) : me x t = x (e t) := by
    have hc := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ => X) x (e t)
    rw [e.symm_apply_apply] at hc
    exact hc
  simp_rw [hh]
  rw [← e.prod_comp (fun t : ZMod M => K (x t) (x (t+1)))]
  apply Finset.prod_congr rfl
  intro t _
  rw [show e (finRotate M t) = e t + 1 from zmod_finRotate M t]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.cycleZMod_eq_cycleFin
