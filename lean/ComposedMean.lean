import NativeBudgetInterface
import NamedMeanOnly
import TranslatedIntegral

noncomputable section
namespace YangMills.PurityGap.Packet5.ComposedMean
open Filter Set Function MeasureTheory YM YM.Extraction YM.Extraction.MovingTest YM.EveryPhase
open YangMills.PurityGap.NativeOSCutoff
open YM.Extraction.ComposedMark YM.Extraction.Banks YM.Table.Pairing YMAudit
open YangMills.PurityGap.Packet5.NativeBudgetInterface
open YangMills.PurityGap.Packet5.OrderedThermal
open YangMills.PurityGap.Packet5.OSBandFromSigns
open scoped Topology NNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {G : Gauge} (C : Family G) (S : Table C.book)

theorem limits_value_congr {f : Order} {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : ℕ → Prop} {U W : ℕ → ℕ → X} {u w : X}
    (hu : f.limits A U u) (hw : f.limits B W w)
    (h : f.late (fun N p => U N p = W N p)) : u = w := by
  obtain ⟨hA,urow,hu,hu'⟩ := hu
  obtain ⟨hB,wrow,hw,hw'⟩ := hw
  refine tendsto_nhds_unique (l := (atTop : Filter ℕ)) (hu'.congr' ?_) hw'
  filter_upwards [hA,hB,h] with k hkA hkB hk
  exact tendsto_nhds_unique ((hu _ hkA).congr' hk) (hw _ hkB)

/-- Identify the actual table value of the composite mark by the finite
translation identity plus unique ordered limits. No moving-test hypothesis:
the integer stride 2 makes each of the three companion tests fixed. -/
theorem composed_tableMean (f : Order) (O : f.Ordered C S) (H : C.Makes) (Hs : S.Hierarchy)
    (Q : Table.PastTest C.book timeAxis) (L n : ℕ) (hL : strictCap Q L) (Δ : ℝ) :
    tableMean C S (K Q L 2 n (Real.exp (-(2:ℝ)*Δ)) hL) = rawStencil C S Q Δ n := by
  let q := Real.exp (-(2:ℝ)*Δ)
  let A := K Q L 2 n q hL
  let Test (j : Fin 3) := rawTest Q (delays 2 n j)
  let U (j : Fin 3) (N p : ℕ) := pairedRead C N p Q (delayed Q (delays 2 n j))
  have hU (j : Fin 3) : f.limits (fun p => suitable C.S p (Test j)) (U j) (rawHeat C S Q (n+j.val)) := by
    have H := O.reads (Q.n+Q.n) (tied Q.v Q.v timeAxis) (Test j)
    have hread :
        (Test j).applyTo (fun x => S.read x (tied Q.v Q.v timeAxis)) = rawHeat C S Q (n+j.val) := by
      have hh := translatedIntegral S Hs.laws.toSymmetric Hs.smooth Q Q ((delays 2 n j:ℕ):ℝ≥0)
      have hd : ((delays 2 n j:ℕ):ℝ≥0) = ((n+j.val:ℕ):ℝ≥0) + ((n+j.val:ℕ):ℝ≥0) := by
        exact_mod_cast (show delays 2 n j = (n+j.val)+(n+j.val) by simp [delays, Nat.mul_two])
      change (withOther Q (translated Q ((delays 2 n j : ℕ) : ℝ) (Nat.cast_nonneg _))).applyTo
        (fun x => S.read x (tied Q.v Q.v timeAxis)) = _
      exact hh.trans (by rw [hd]; rfl)
    rw [hread] at H
    exact H
  have hc := limits_map₂ (fun z : ℂ × ℂ => (q:ℂ)*z.1-(1+(q:ℂ))*z.2)
    ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)) (hU 0) (hU 1)
  have hl := limits_map₂ (fun z : ℂ × ℂ => z.1+z.2)
    (continuous_fst.add continuous_snd) hc (hU 2)
  have hr : ∀ᶠ k : ℕ in atTop, Fits C Q (f.per k) L 2 n := by
    have base := f.per.cofinal.eventually (reading C.S Q.f)
    have dl := eventually_all.mpr fun j : Fin 3 =>
      f.per.cofinal.eventually (reading C.S (delayed Q (delays 2 n j)).f)
    have raw := eventually_all.mpr fun j : Fin 3 =>
      f.per.cofinal.eventually (reading C.S (Test j))
    have push := eventually_all.mpr fun j : Fin 3 =>
      f.per.cofinal.eventually (reading C.S (fixedPair Q L (delays 2 n j)))
    filter_upwards [base,dl,raw,push] with k a b c d
    exact ⟨a,b,c,d⟩
  have hq : ∀ᶠ j : ℕ in atTop, C.sufficient (f.mesh j) (tied Q.v Q.v timeAxis) :=
    eventually_all.mpr fun i => f.mesh.cofinal.eventually
      (eventually_ge_atTop (C.ref (tied Q.v Q.v timeAxis i).1))
  have hEq : f.late fun N p =>
      mean C A N p = (q:ℂ)*U 0 N p-(1+(q:ℂ))*U 1 N p+U 2 N p := by
    filter_upwards [hr] with k hk
    filter_upwards [hq] with j hj
    have h := fixedMean_is_threeReads C (N := f.mesh j) Q L 2 n q hL hk H hj
    change mean C A (f.mesh j) (f.per k) =
      ∑ i : Fin 3, coefficients q i * U i (f.mesh j) (f.per k) at h
    rw [h, Fin.sum_univ_three]
    simp [coefficients]; ring
  exact limits_value_congr (O.reads A.n A.v A.f) hl hEq

/-- The same complex identity expressed in the actual native OS chamber.
No equality of OS data between phases or unrelated Hilbert spaces is used. -/
theorem composed_tableMean_heat (f : Order) (O : f.Ordered C S) (H : C.Makes) (Hs : S.Hierarchy)
    (Q : Table.PastTest C.book timeAxis) (L n : ℕ) (hL : strictCap Q L)
    (V : OS.Chamber S timeAxis) (hQ : tsupport Q.f ⊆ orderedWindow Q.n) (Δ : ℝ) :
    let q := Real.exp (-(2:ℝ)*Δ)
    let x := smear V Q
    let heat (k : ℕ) := inner ℂ x (V.flow.E ((k:ℝ≥0)+(k:ℝ≥0)) x)
    tableMean C S (K Q L 2 n q hL) =
      (q:ℂ)*heat n-(1+(q:ℂ))*heat (n+1)+heat (n+2) := by
  dsimp only
  rw [composed_tableMean C S f O H Hs Q L n hL Δ]
  simp only [rawStencil, rawHeat, ← heatGram V Hs.laws.toSymmetric Hs.smooth _ Q Q hQ hQ]

theorem everyActorOpenBand_of_explicitBudgetAndK {f : Order} (F : Spec.Final C f S) (L : Almanac F)
    {Δ : ℝ} (hd : 0 < Δ)
    (hMark : ∀ Q : Table.PastTest C.book timeAxis, tsupport Q.f ⊆ orderedWindow Q.n →
      ∃ᶠ n in atTop, ∃ L : ℕ, ∃ hL : strictCap Q L,
        FiniteBudget C f (K Q L 2 n (Real.exp (-(2:ℝ)*Δ)) hL) Δ) :
    ∀ i, (L.actors i).momentum.region (energyBand Δ) = 0 := by
  apply everyActorOpenBand_of_explicitBudget C F L hd
  intro Q hQ
  exact (hMark Q hQ).mono fun n ⟨cap,hcap,h⟩ =>
    ⟨_,h,composed_tableMean C S f F.room.ordered F.room.cutoff F.room.kernel Q cap n hcap Δ⟩

#print axioms limits_value_congr
#print axioms composed_tableMean
#print axioms composed_tableMean_heat
#print axioms everyActorOpenBand_of_explicitBudgetAndK
end YangMills.PurityGap.Packet5.ComposedMean
