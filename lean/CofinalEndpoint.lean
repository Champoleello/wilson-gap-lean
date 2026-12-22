import TraceEndpoint
import ExchangeThreshold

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
open YangMills.PurityGap.Packet6 YangMills.PurityGap.Exchange
open MeasureTheory YangMills.PurityGap.Packet4.TopBridge
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book}

/-- The witness box fits inside every sufficiently large physical volume.
The cutoff may depend on the volume. -/
theorem row_of_seed {k p : ℕ} {T : ℝ} (hv : 2*T ≤ volumePeriod C p)
    (h : SeedRow (wilsonFamily C) (1/4097) T k p) : RowMcircle C T k p := by
  obtain ⟨P,hP,hcap,hs⟩ := h
  let t := P - 2
  have ht : (aLength t).val = P := by dsimp [t,aLength]; omega
  change _ ≤ ((C.S.denominator k).val:ℝ)*T at hcap
  have hfit : 2*(P:ℝ) ≤ ((C.side k p).val:ℝ) := by
    change 2*T ≤ (C.S.period p).val at hv
    have H := mul_le_mul_of_nonneg_right hv (show 0 ≤ ((C.S.denominator k).val:ℝ) by positivity)
    rw [show ((C.side k p).val:ℝ) = ((C.S.period p).val:ℝ)*((C.S.denominator k).val:ℝ)
      by simp [Schedule.side]]
    calc
      _ ≤ 2 * (((C.S.denominator k).val:ℝ)*T) := by linarith only [hcap]
      _ = (2*T) * ((C.S.denominator k).val:ℝ) := by ring
      _ ≤ _ := H
  have hm := (seed_iff (wilsonFamily C) k p P).mp hs
  exact ⟨t, by simpa only [show t+2 = P from ht] using hm, by rw [ht]; exact_mod_cast hfit,
    by simpa only [ht] using hcap⟩

theorem trace_of_row (H : C.Makes) {T : ℝ} (ht : 0 < T)
    {k p : ℕ} (hm : RowMcircle C T k p) : ThermalRow C H (rate T) k p := by
  obtain ⟨t,hmc,hlo,hcut⟩ := hm
  let s := (C.side k p).val-2
  have hside : aLength s = C.side k p := by
    have hh : 2 ≤ (aLength t).val := by unfold aLength; dsimp; omega
    apply Subtype.ext; change s+2=(C.side k p).val; dsimp only [s]; omega
  exact physicalThermal C k p (beta_nonneg C H k p) s t hside hmc hlo T ht hcut

theorem trace_of_hits (u : Order) (H : C.Makes) {T : ℝ} (ht : 0 < T)
    (hits : Often u (SeedRow (wilsonFamily C) (1/4097) T)) :
    Often u (ThermalRow C H (rate T)) := by
  have hv : Tendsto (volumePeriod C) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop
  have he := (hv.comp u.per.cofinal).eventually (eventually_ge_atTop (2*T))
  exact (hits.and_eventually he).mono fun _ h => h.1.mono fun _ hr =>
    trace_of_row C H ht (row_of_seed C h.2 hr)

theorem gap_of_hits {f : Order} (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {T : ℝ} (ht : 0 < T)
    (hits : Often u (SeedRow (wilsonFamily C) (1/4097) T)) :
    Gap C L (rate T) :=
  gap_of_trace C F L u O (rate_pos ht) (trace_of_hits C u F.room.cutoff ht hits)

theorem gap_of_certificate {f : Order} (F : Spec.Final C f S) (L : Almanac F)
    {s T : ℝ} {n : ℕ} (cert : Certificate s n) (h : SeedAlong (wilsonFamily C) s T) :
    Gap C L (rate (2^n*T)) := by
  have hM := amplifyAlong (wilsonFamily C) cert (beta_nonneg C F.room.cutoff) h
  exact ⟨rate_pos hM.1, everyActorOpenBand_of_mcircleAlong C F L hM,
    everyActorEndpoint_of_mcircleAlong C F L hM⟩

theorem gap_of_certificate_hits {f : Order} (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {s T : ℝ} {n : ℕ}
    (cert : Certificate s n) (ht : 0 < T) (hits : Often u (SeedRow (wilsonFamily C) s T)) :
    Gap C L (rate (2^n*T)) := by
  apply gap_of_hits C F L u O (by positivity)
  exact hits.mono fun i hi => hi.mono fun j h =>
    amplifyRow (wilsonFamily C) cert (beta_nonneg C F.room.cutoff _ _) h

#print axioms row_of_seed
#print axioms trace_of_row
#print axioms trace_of_hits
#print axioms gap_of_hits
#print axioms gap_of_certificate
#print axioms gap_of_certificate_hits
end YangMills.PurityGap.Rows
