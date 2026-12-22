import ConditionalActorEndpoint
import CofinalRows

/-! Restore the sign of a fixed mark using hits in both ordered limits.
No diagonal convergence or common good mesh subsequence is assumed. -/
noncomputable section
namespace YangMills.PurityGap.Rows
open Filter Set YM YM.Extraction YM.Extraction.Banks YM.Extraction.MovingTest
open YM.Extraction.ComposedMark YM.EveryPhase YM.Table.Pairing
open YangMills.PurityGap.NativeOSCutoff
open YangMills.PurityGap.Packet5.NativeMcircleBudget YangMills.PurityGap.Packet5.NativeBudgetInterface
open YangMills.PurityGap.Packet5.OrderedThermal YangMills.PurityGap.Packet5.OSBandFromSigns
open YangMills.PurityGap.Packet5.ComposedMean YangMills.PurityGap.Packet5.CoverCutover
open YangMills.PurityGap.Packet5.ConditionalEndpoint
open YangMills.PurityGap.Packet6
open MeasureTheory YMThermalHS YM.Lattice YM.Slice.OpenConcat
open YangMills.PurityGap.Packet4.PhysicalDiagonal YangMills.PurityGap.Packet4.MarkedGauge
open YangMills.PurityGap.Packet4.TopBridge YangMills.PurityGap.Packet4.OrderedWord
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] YangMills.PurityGap.Packet4.OrderedWord.linkProb
  YangMills.PurityGap.Packet4.OrderedWord.linkLeft YangMills.PurityGap.Packet4.OrderedWord.linkRight
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book}

/-- A direct condition on the actual isotropic periodic box. All quantities
refer to the same Wilson measure and physical transfer matrix. -/
def ThermalRow (H : C.Makes) (Δ : ℝ) (N p : ℕ) : Prop :=
  let M := (C.side N p).val
  rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar /
    (nativeLambda C N p (beta_nonneg C H N p))^M - 1 ≤
      Real.exp (-Δ * volumePeriod C p) / 4096

/-- The variance argument of NativeMcircleBudget.rowBudget with the
thermal estimate isolated from its sufficient finite-witness premise. -/
theorem traceBudget {a : YM.Axis} (H : C.Makes) (A : Table.PastTest C.book a) (d n N p : ℕ)
    {Δ : ℝ} (hΔ : 0 < Δ) (htr : ThermalRow C H Δ N p)
    (B : Slice.Brick a g.core (C.side N p))
    (rd : let hβ := beta_nonneg C H N p
      ClusterReadout C N p A (sparseBrick C N p B d n Δ)
        (finiteBasis C N p hβ) (nativeLambda C N p hβ))
    (hmark : SparseIdentity C N p (beta_nonneg C H N p) B d n Δ) :
    let c := vacuumMark C N p (beta_nonneg C H N p) (sparseBrick C N p B d n Δ)
    let m := mean C A N p
    let v := variance m (gram C A N p)
    0 ≤ c.re ∧ 0 ≤ v ∧ ‖m-c‖^2 ≤
      (Real.exp (-Δ*volumePeriod C p)/4096)*v := by
  let hβ := beta_nonneg C H N p
  let M := (C.side N p).val
  let lam := nativeLambda C N p hβ
  let b := finiteBasis C N p hβ
  let o := finiteGround C N p hβ
  let R := normalizedClusterR C N p lam
  let K := sparseBrick C N p B d n Δ
  let X := normalizedClusterX C N p K lam
  let z := (diagTrace b (R^M)).re
  have hfit : 2*K.width+2 ≤ M := rd.fit
  have hM : 2 ≤ M := by omega
  have hz : z = rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar / lam^M :=
    (eq_div_iff (pow_ne_zero _ rd.pos.ne')).2 ((mul_comm _ _).trans rd.partition.symm)
  have ht := htr
  change rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar / lam^M - 1 ≤
    Real.exp (-Δ*volumePeriod C p)/4096 at ht
  rw [← hz] at ht
  have hsign : 0 ≤ (vacuumMark C N p hβ K).re :=
    finiteSparseVacuumOfTrace C N p hβ B hM d n Δ hΔ.le ht hmark
  obtain ⟨_,_,he,hr,ho,hq'⟩ := finiteSpectrum C N p hβ
  have hvar : 0 ≤ variance (mean C A N p) (gram C A N p) := by
    unfold variance mean gram
    rw [rd.mean, rd.gram, Complex.div_ofReal_re]
    exact sub_nonneg.mpr (operatorVariance b R X _ he hr hq' M K.width hfit)
  have hpj := nativeClusterProjection C N p A K b o lam rd _ he hr ho hq'
  exact ⟨hsign,hvar,hpj.trans (mul_le_mul_of_nonneg_right ht hvar)⟩

/-- A negative limiting mean would force the residual-corrected expression
to be negative on an entire ordered tail. A single hit there is impossible. -/
theorem mean_nonneg_of_trace (u : YM.Extraction.Order) (O : u.Ordered C S) (H : C.Makes)
    (A : Table.PastTest C.book timeAxis) (d n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hits : Often u (ThermalRow C H Δ))
    (rows : u.late (SparseRow C H A d n Δ)) :
    0 ≤ (tableMean C S A).re := by
  have hm : u.limits (fun p => suitable C.S p A.f) (mean C A) (tableMean C S A) :=
    O.reads _ A.v A.f
  have hr := sameMark_residual_limits C u S O A hΔ
  have hl := limits_map₂ (fun z : ℂ × ℝ => z.1.re+z.2)
    ((Complex.continuous_re.comp continuous_fst).add continuous_snd) hm hr
  by_contra! h
  have neg := Order.neighborhood hl (s := Iio 0)
    (Iio_mem_nhds (show (tableMean C S A).re + 0 < 0 by simpa using h))
  have he : u.late (fun k p => SparseRow C H A d n Δ k p ∧
      (mean C A k p).re + thermalFactor Δ (volumePeriod C p) *
        Real.sqrt (variance (mean C A k p) (gram C A k p)) < 0) := by
    filter_upwards [rows,neg] with i hi hn
    filter_upwards [hi,hn] with j hj hh
    exact ⟨hj,hh⟩
  obtain ⟨k,p,htr,⟨B,rd,hmark⟩,hne⟩ := meet hits he
  have budget := traceBudget C H A d n k p hΔ htr B rd hmark
  exact (not_lt_of_ge (thermal_sign budget.2.1 budget.1 budget.2.2)) hne

/-- The order u may use the full mesh, even when f uses a refinement.
Both must converge to exactly the same table S of the same family. -/
theorem band_of_trace {f : YM.Extraction.Order} (F : Spec.Final C f S) (L : Almanac F)
    (u : YM.Extraction.Order) (O : u.Ordered C S) {Δ : ℝ} (hΔ : 0 < Δ)
    (hits : Often u (ThermalRow C F.room.cutoff Δ)) :
    ∀ i, (L.actors i).momentum.region (energyBand Δ) = 0 := by
  apply nativeActorBand_zero_of_nonselected F L Δ
  apply nativeOpenBand_of_rawSigns C S F.room.kernel F.α.room Δ
  intro Q _
  obtain ⟨cap,hc,hcap⟩ := YM.Extraction.CoverCutover.exists_integer_cap C Q
  apply (Eventually.of_forall (fun n => ?_)).frequently
  rw [← composed_tableMean C S u O F.room.cutoff F.room.kernel Q cap n hcap Δ]
  have he : Real.exp (-(2:ℝ)*Δ) = Real.exp (-Δ*((2:ℕ):ℝ)) := by
    congr 1
    push_cast
    ring
  rw [he]
  apply mean_nonneg_of_trace C u O F.room.cutoff _ 2 n hΔ hits
  have h := late_principal_intake C u Q cap 2 n
    (Real.exp (-Δ*((2:ℕ):ℝ))) hc hcap F.room.cutoff
  exact h.mono fun i hi => hi.mono fun j hB =>
    sparseRow_of_cover C F.room.cutoff Q (u.mesh j) (u.per i) cap 2 n Δ hcap hB

/-- Explicitly include both the open-band and the three endpoint conclusions. -/
def Gap {f : YM.Extraction.Order} {F : Spec.Final C f S} (L : Almanac F) (Δ : ℝ) : Prop :=
  0 < Δ ∧ (∀ i, (L.actors i).momentum.region (energyBand Δ) = 0) ∧
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (halfBand Δ) =
        (innerSL ℂ (L.actors i).operators.vacuum).smulRight (L.actors i).operators.vacuum ∧
      (L.actors i).momentum.region (forbidden Δ) = 0 ∧
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (L.actors i).momentum.region (highBand Δ) x = x

theorem gap_of_trace {f : YM.Extraction.Order} (F : Spec.Final C f S) (L : Almanac F)
    (u : YM.Extraction.Order) (O : u.Ordered C S) {Δ : ℝ} (hΔ : 0 < Δ)
    (hits : Often u (ThermalRow C F.room.cutoff Δ)) :
    Gap C L Δ := by
  have hz := band_of_trace C F L u O hΔ hits
  exact ⟨hΔ, hz, every_actor_endpoint L hΔ hz⟩

#print axioms traceBudget
#print axioms mean_nonneg_of_trace
#print axioms band_of_trace
#print axioms gap_of_trace
end YangMills.PurityGap.Rows
