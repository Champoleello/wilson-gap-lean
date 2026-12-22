import NativeMcircleBudget
import ComposedMean
import CoverPrincipalIntake
import NativeOpenOperatorsSplit

noncomputable section
namespace YangMills.PurityGap.Packet5.ConditionalEndpoint
open Filter Set YM YM.Extraction.Banks YM.Extraction.ComposedMark YM.Extraction.PeriodicCut
open YM.Extraction.MovingTest YM.EveryPhase YMThermalHS
open YangMills.PurityGap.NativeOSCutoff
open YangMills.PurityGap.Packet4.TopBridge YangMills.PurityGap.Packet4.OrderedWord
open YangMills.PurityGap.Packet5.NativeMcircleBudget YangMills.PurityGap.Packet5.NativeBudgetInterface
open YangMills.PurityGap.Packet5.ComposedMean YangMills.PurityGap.Packet5.CoverCutover
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {g : GaugeGroup} (C : Family g.core) {a : Axis}

theorem actualBrick_eq_sparseBrick (N p d n : ℕ) (Δ : ℝ)
    (B : Slice.Brick a g.core (C.side N p)) :
    actualBrick C N p d n (Real.exp (-Δ*(d:ℝ))) B = sparseBrick C N p B d n Δ := by
  exact actualBrick_sparse C N p d n (Real.exp (-Δ*(d:ℝ))) B
    (sparseDelay_le (d*(C.S.denominator N).val) n)

/-- No extra sign or variance assumption on the cover row. -/
theorem sparseRow_of_cover (H : C.Makes) (Q : Table.PastTest C.book a)
    (N p cap d n : ℕ) (Δ : ℝ) (hcap : strictCap Q cap)
    (hrow : PrincipalIntake C Q N p cap d n (Real.exp (-Δ*(d:ℝ))) hcap) :
    SparseRow C H (K Q cap d n (Real.exp (-Δ*(d:ℝ))) hcap) d n Δ N p := by
  let q := Real.exp (-Δ*(d:ℝ))
  obtain ⟨B,_,hshape,hread,_⟩ := hrow
  obtain ⟨_,_,_,_,hb,hfit,_,_,_⟩ := hshape
  have he := actualBrick_eq_sparseBrick C N p d n Δ B
  have hwidth : B.width < (C.side N p).val := by
    have hh := actualBrick_width C N p d n q B
    change 2*(actualBrick C N p d n q B).width+2 ≤ (C.side N p).val at hfit
    rw [hh] at hfit
    omega
  let hβ := beta_nonneg C H N p
  let lam := nativeLambda C N p hβ
  let s := d*(C.S.denominator N).val
  have hi : SparseIdentity C N p hβ B d n Δ :=
    normalized_open_stencil C N p Q H B hwidth hb hβ lam (sparseDelay s n)
      ((n+2)*s) (sparseDelay_le s n) (fun j => (SparseStencil.weights q j : ℂ))
  refine ⟨B, ?_, hi⟩
  have hr : ClusterReadout C N p (K Q cap d n q hcap) (actualBrick C N p d n q B)
      (finiteBasis C N p hβ) lam := hread
  exact he ▸ hr

/-- At each fixed sparse index use the same test and extracted row throughout. -/
theorem finiteBudget_of_cover (f : YM.Extraction.Order) (H : C.Makes)
    (Q : Table.PastTest C.book a) (cap d n : ℕ) (hc : 0 < cap)
    (hcap : strictCap Q cap) {t₀ : ℝ} (hMc : McircleAlong (wilsonFamily C) t₀) :
    FiniteBudget C f (K Q cap d n (Real.exp (-(rate t₀)*(d:ℝ))) hcap) (rate t₀) := by
  apply finiteBudget_of_mcircleAlong C f H _ d n hMc
  have h := late_principal_intake C f Q cap d n
    (Real.exp (-(rate t₀)*(d:ℝ))) hc hcap H
  exact h.mono fun k hk => hk.mono fun j hB =>
    sparseRow_of_cover C H Q (f.mesh j) (f.per k) cap d n (rate t₀) hcap hB

/-- Conditional same-family endpoint. The literal written McircleAlong is the
sole extra assumption beyond the prepared Final and its Almanac. -/
theorem everyActorOpenBand_of_mcircleAlong {S : Table C.book} {f : YM.Extraction.Order}
    (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily C) t₀) :
    ∀ i, (L.actors i).momentum.region (energyBand (Real.log (63/32 : ℝ)/t₀)) = 0 := by
  apply everyActorOpenBand_of_explicitBudgetAndK C S F L (rate_pos hMc.1)
  intro Q _
  obtain ⟨cap,hc,hcap⟩ := YM.Extraction.CoverCutover.exists_integer_cap C Q
  apply (Filter.Eventually.of_forall (fun n => ?_)).frequently
  refine ⟨cap,hcap,?_⟩
  have hB := finiteBudget_of_cover C f F.room.cutoff Q cap 2 n hc hcap hMc
  have hq : Real.exp (-(rate t₀)*((2:ℕ):ℝ)) = Real.exp (-(2:ℝ)*rate t₀) := by
    congr 1 <;> push_cast <;> ring
  simpa only [hq] using hB

#print axioms actualBrick_eq_sparseBrick
#print axioms sparseRow_of_cover
#print axioms finiteBudget_of_cover
#print everyActorOpenBand_of_mcircleAlong
#print axioms everyActorOpenBand_of_mcircleAlong
end YangMills.PurityGap.Packet5.ConditionalEndpoint
