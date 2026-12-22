import RateWilson
import TraceEndpoint

/-! The quantitative improvement changes the estimate in a sufficiently
late volume tail. It preserves the given table, phases, F and L. -/
noncomputable section
namespace YangMills.PurityGap.Rate
open MeasureTheory Filter YM YM.Extraction YM.EveryPhase YM.Lattice
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Packet4.PhysicalDiagonal YangMills.PurityGap.Packet4.OrderedWord
open YangMills.PurityGap.Packet4.TopBridge YangMills.PurityGap.Packet5.NativeMcircleBudget
open YangMills.PurityGap.Packet5.OrderedThermal YangMills.PurityGap.Packet5.NativeBudgetInterface
attribute [local instance] YangMills.PurityGap.Packet4.OrderedWord.linkProb
  YangMills.PurityGap.Packet4.OrderedWord.linkLeft YangMills.PurityGap.Packet4.OrderedWord.linkRight
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book} {f : YM.Extraction.Order}

/-- Conversion to native finite transfer data at the same coupling.
The equality of the two ground eigenvalues is inherited from P1-4. -/
theorem native (H : C.Makes) {k p : ℕ} {y K T : ℝ} {B : ℕ}
    (hK : 1 < K) (hT : 0 < T) (hu : y ≤ 1/8191)
    (habs : ∀ a : ℕ, B ≤ a → (66*y)^a ≤ (1/K)^a/64)
    (hv : ((4*(B+1):ℕ):ℝ)*T ≤ volumePeriod C p)
    (hs : Initial (wilsonFamily C) y T k p) :
    ThermalRow C H (Real.log K/T) k p := by
  obtain ⟨t,hβ,hcut,hbase⟩ := hs
  let W := wilsonFamily C
  let M := (C.side k p).val
  let A : ℕ := 4*(B+1)
  have hlo : A*(aLength t).val ≤ M := by
    change ((aLength t).val:ℝ) ≤ ((C.S.denominator k).val:ℝ)*T at hcut
    change (A:ℝ)*T ≤ (C.S.period p).val at hv
    have hh : (A:ℝ)*((aLength t).val:ℝ) ≤ (M:ℝ) := by
      calc
        _ ≤ A*(((C.S.denominator k).val:ℝ)*T) :=
          mul_le_mul_of_nonneg_left hcut (by positivity)
        _ = A*T*((C.S.denominator k).val:ℝ) := by ring
        _ ≤ ((C.S.period p).val:ℝ)*((C.S.denominator k).val:ℝ) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
        _ = _ := by simp [M,Schedule.side]
    exact_mod_cast hh
  have ht : 2 ≤ (aLength t).val := by unfold aLength; dsimp; omega
  have hM : 2 ≤ M := ht.trans ((Nat.le_mul_of_pos_left _ (by unfold A; omega)).trans hlo)
  let s := M-2
  have hside : aLength s = C.side k p := by
    apply Subtype.ext; change s+2=M; dsimp only [s]; omega
  have he : (aLength s).val = (C.side k p).val := congrArg Subtype.val hside
  have hh := actual_decay W k p t s hβ hK hT hu hbase habs (by rw [he]; exact hlo) he hcut
  let R (d : YM.Lattice.Side) := rectangularWilsonPartition g d.val d.val (C.beta k p)
    g.core.probHaar / (physicalLambda (L := d.val) g.core.probHaar (C.beta k p) hβ 0)^d.val - 1
  change R (C.side k p) ≤ _
  rw [← hside]
  change rectangularWilsonPartition g (aLength s).val (aLength s).val (C.beta k p) g.core.probHaar /
    (an_physicalLambda (L := aCube s) g.core.probHaar (C.beta k p) hβ 0)^(aLength s).val - 1 ≤ _ at hh
  rw [cubeGroundEq] at hh
  exact hh

theorem gaps (F : Spec.Final C f S) (L : Almanac F)
    (u : YM.Extraction.Order) (O : u.Ordered C S) {y K T : ℝ}
    (hK : 1 < K) (hT : 0 < T) (hy : 0 ≤ y) (hu : y ≤ 1/8191)
    (hr : 66*y < 1/K) (hits : Often u (Initial (wilsonFamily C) y T)) :
    Gap C L (Real.log K/T) := by
  obtain ⟨B,hB⟩ := absorb hy hr
  have hv : Tendsto (volumePeriod C) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop
  have he := (hv.comp u.per.cofinal).eventually
    (eventually_ge_atTop (((4*(B+1):ℕ):ℝ)*T))
  apply gap_of_trace C F L u O (div_pos (Real.log_pos hK) hT)
  exact (hits.and_eventually he).mono fun _ h => h.1.mono fun _ hr' =>
    native C F.room.cutoff hK hT hu hB h.2 hr'

theorem seed_hits (F : Spec.Final C f S) (L : Almanac F)
    (u : YM.Extraction.Order) (O : u.Ordered C S) {T : ℝ} (ht : 0 < T)
    (h : Often u (SeedRow (wilsonFamily C) (1/4097) T)) :
    Gap C L (Real.log 124 / T) := by
  apply gaps C F L u O (by norm_num) ht (by norm_num : (0:ℝ) ≤ 1/8191) le_rfl (by norm_num)
  exact h.mono fun _ hi => hi.mono fun _ hh =>
    initial_of_seed _ (beta_nonneg C F.room.cutoff _ _) hh

theorem hits44 (F : Spec.Final C f S) (L : Almanac F)
    (u : YM.Extraction.Order) (O : u.Ordered C S) {T : ℝ} (ht : 0 < T)
    (h : Often u (SeedRow (wilsonFamily C) (1/44) T)) :
    Gap C L (Real.log 1180 / (256*T)) := by
  apply gaps C F L u O (by norm_num) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1/78000) (by norm_num) (by norm_num)
  exact h.mono fun _ hi => hi.mono fun _ hh =>
    initial44 _ (beta_nonneg C F.room.cutoff _ _) hh

theorem hits_of_along (u : YM.Extraction.Order) {s T : ℝ} (h : SeedAlong (wilsonFamily C) s T) :
    Often u (SeedRow (wilsonFamily C) s T) := by
  obtain ⟨_,p₀,hp⟩ := h
  apply Eventually.frequently
  filter_upwards [u.per.cofinal.eventually (eventually_ge_atTop p₀)] with i hi
  obtain ⟨k₀,hk⟩ := hp (u.per i) hi
  exact (u.mesh.cofinal.eventually (eventually_atTop.2 ⟨k₀,hk⟩)).frequently

/-- Same three premises as the historical endpoint. -/
theorem improved (F : Spec.Final C f S) (L : Almanac F) {t₀ : ℝ}
    (hMc : McircleAlong (wilsonFamily C) t₀) :
    Gap C L (Real.log 124 / t₀) :=
  seed_hits C F L f F.room.ordered hMc.1 (hits_of_along C f ((along_iff _ _).mpr hMc))

theorem improved44 (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily C) (1/44) T) :
    Gap C L (Real.log 1180 / (256*T)) :=
  hits44 C F L f F.room.ordered h.1 (hits_of_along C f h)

theorem comparison : 7 * Real.log (63/32:ℝ) < Real.log 124 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < (63/32:ℝ)^7)
    (by norm_num : (63/32:ℝ)^7 < 124)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

#print axioms native
#print axioms gaps
#print axioms seed_hits
#print axioms hits44
#print axioms hits_of_along
#print improved
#print axioms improved
#print axioms improved44
#print axioms comparison
end YangMills.PurityGap.Rate
