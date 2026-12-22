import WindowLog

/-! No loss of a factor in the power-law criterion. All strict subrates
hold for one and the same reconstruction. A countable union gives the
open band at the exact ratio. No occupancy at that endpoint is claimed. -/
noncomputable section
namespace YangMills.PurityGap.Window
open Filter Set MeasureTheory YM YM.Extraction YM.EveryPhase YM.Spectral
open YangMills.PurityGap.Rows YangMills.PurityGap.NativeOSCutoff YangMills.PurityGap.Packet6
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core) {f : Order} {S : Table C.book}
  (F : Spec.Final C f S) (L : Almanac F)

theorem close_gap {D : ℝ} (hd : 0 < D)
    (h : ∀ M : ℝ, 0 < M → M < D → Gap C L M) : Gap C L D := by
  let Q := {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < D}
  have eq : energyBand D = ⋃ q : Q, energyBand (q.val:ℝ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show z timeAxis < D from hz.2)
      exact mem_iUnion.mpr ⟨⟨q,hz.1.trans hq,hq'⟩,hz.1,hq⟩
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact ⟨hq.1,hq.2.trans q.property.2⟩
  have hm (r : ℝ) : MeasurableSet (energyBand r) :=
    ((isOpen_lt continuous_const Mink.clock_cont).inter
      (isOpen_lt Mink.clock_cont continuous_const)).measurableSet
  have hz : ∀ i, (L.actors i).momentum.region (energyBand D) = 0 := by
    intro i
    ext1 x
    apply ((L.actors i).momentum.null_pair (hm D) x).mp
    rw [eq]
    apply measure_iUnion_null
    intro q
    apply ((L.actors i).momentum.null_pair (hm (q.val:ℝ)) x).mpr
    rw [(h _ q.property.1 q.property.2).2.1 i]
    rfl
  exact ⟨hd,hz,every_actor_endpoint L hd hz⟩

theorem exact_log_gap (u : Order) (O : u.Ordered C S) {A a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (h : Often u (LogRow C A a c)) :
    Gap C L (a/c) :=
  close_gap C F L (div_pos ha hc) fun _ hm hb =>
    log_gap C F L u O hm hc ((lt_div_iff₀ hc).mp hb) h

theorem exact_prescribed {A a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop, LogRow C A a c k p) :
    Gap C L (a/c) :=
  close_gap C F L (div_pos ha hc) (log_prescribed C F L hc h)

#print axioms close_gap
#print axioms exact_log_gap
#print axioms exact_prescribed
end YangMills.PurityGap.Window

