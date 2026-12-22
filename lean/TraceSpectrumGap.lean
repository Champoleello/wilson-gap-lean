import TraceEndpoint
import YM.TraceExtension.WilsonTrace

/-! The selected trace is centred. Its whole spectral measure, including
the energy origin, is therefore supported above any certified gap. -/
noncomputable section
namespace YangMills.PurityGap.ProbeGap
open MeasureTheory Metric Set Filter YM YM.Spec YM.EveryPhase YM.TraceExtension
open YM.Boundary YM.Spectral YM.Next.BOUNDARY YangMills.PurityGap.Packet6 YangMills.PurityGap.Rows
open scoped InnerProductSpace Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book}
  {f : Extraction.Order} (F : Final C f S) (L : Almanac F)

theorem low_m (Δ : ℝ) : MeasurableSet (lowBand Δ) :=
  (isOpen_lt Mink.clock_cont continuous_const).measurableSet

theorem high_m (Δ : ℝ) : MeasurableSet (highBand Δ) :=
  (isClosed_le continuous_const Mink.clock_cont).measurableSet

theorem selected_high {Δ : ℝ} (h : Gap C L Δ) :
    ∀ x : F.action.operators.H, inner ℂ F.action.operators.vacuum x = 0 →
      F.action.momentum.region (highBand Δ) x = x := by
  have hh := (h.2.2 F.α.atPoint).2.2
  rw [L.baseR] at hh
  exact hh

theorem low_null {Δ : ℝ} (h : Gap C L Δ) {μ : Measure E4} (hm : TraceSpectrum F μ) :
    μ (lowBand Δ) = 0 := by
  have ht (φ : Probe E4) :
      (μ.withDensity fun p => (probeWeight φ p : ℝ≥0∞)) (lowBand Δ) = 0 := by
    let x := excitation F.action.operators (pinned F) φ
    let P := F.action.momentum
    rw [← hm.core φ,PVM.null_pair (s := lowBand Δ) _ (low_m Δ)]
    have hi : lowBand Δ ∩ highBand Δ = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun p hp => (not_lt.mpr (show Δ ≤ p timeAxis from hp.2)) hp.1
    have hh := selected_high C F L h x (pinned_centered F φ)
    change P.region (lowBand Δ) x = 0
    rw [← hh,← ContinuousLinearMap.comp_apply,P.joins (low_m Δ) (high_m Δ),hi,P.none]
    rfl
  have hh : ⋃ m : ℕ, lowBand Δ ∩ closedBall 0 (m:ℝ) = lowBand Δ := by
    rw [← inter_iUnion,iUnion_closedBall_nat,inter_univ]
  rw [← hh]
  refine measure_iUnion_null fun i => ?_
  obtain ⟨φ,hφ⟩ := probe_one i
  rw [← local_weight hφ μ ((low_m Δ).inter isClosed_closedBall.measurableSet) inter_subset_right]
  exact measure_mono_null inter_subset_left (ht φ)

def Visible : Prop := ∃ r : ℝ, 0 < r ∧ euclidean F r ≠ 0

theorem nonzero_measure (h : Visible C F) {μ : Measure E4} (hm : TraceSpectrum F μ) :
    μ ≠ 0 := by
  obtain ⟨r,hr,hne⟩ := h
  rintro rfl
  apply hne
  rw [hm.laplace r hr]
  simp [OS.Semigroup.transform]

/-- A nonzero centred trace supplies a finite upper bound for every
candidate gap for the same extraction. No numerical mass is postulated. -/
theorem finite_ceiling (h : Visible C F) :
    ∃ B : ℝ, 0 < B ∧ ∀ Δ, Gap C L Δ → Δ < B := by
  obtain ⟨μ,hm,_⟩ := traceSpectrum_exists F
  have hn := nonzero_measure C F h hm
  obtain ⟨n,hpos⟩ : ∃ n : ℕ, μ (lowBand (n+1)) ≠ 0 := by
    by_contra! h
    have he : ⋃ n : ℕ, lowBand (n+1) = univ := by
      apply eq_univ_of_forall
      intro p
      obtain ⟨n,ho⟩ := exists_nat_gt (p timeAxis)
      exact mem_iUnion.mpr ⟨n,show p timeAxis < (n:ℝ)+1 by linarith⟩
    exact hn (Measure.measure_univ_eq_zero.mp (he ▸ measure_iUnion_null h))
  refine ⟨(n:ℝ)+1,by positivity,fun Δ hΔ => ?_⟩
  by_contra! he
  exact hpos (measure_mono_null (fun _ hx => lt_of_lt_of_le hx he) (low_null C F L hΔ hm))

#print axioms low_null
#print axioms nonzero_measure
#print axioms finite_ceiling
end YangMills.PurityGap.ProbeGap
