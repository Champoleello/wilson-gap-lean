import LowerMesh
import TraceSpectrumGap
import FractionEndpoint

/-! A necessary *physical* size, without assuming any purity witness exists.
The centred trace needs to be visible on just one selected refinement for
each prescribed volume sequence. The proof retains the order of the limits. -/
noncomputable section
namespace YangMills.PurityGap.ProbeGap
open MeasureTheory Filter YM YM.Spec YM.Extraction YM.EveryPhase YM.TraceExtension
open YangMills.PurityGap.Rows YangMills.PurityGap.Exchange
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book} {f : Order}

/-- A nonzero ultraviolet coefficient suffices for visibility. -/
theorem visible_of_limit (F : Final C f S) {A : ℝ} (ha : 0 < A)
    (ht : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • euclidean F r)
      (𝓝[>] 0) (𝓝 (A:ℂ))) : Visible C F := by
  by_contra hn
  unfold Visible at hn
  push Not at hn
  have he : (A:ℂ) = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hn r hr,smul_zero]
  exact ha.ne' (by exact_mod_cast he)

def SeesTrace : Prop :=
  ∀ u : Sequence, ∃ (v : Sequence) (f : Order) (S : Table C.book)
    (F : Final C f S) (_ : Almanac F),
    (Order.mk Sequence.full (u.after v)).Ordered C S ∧ Visible C F

def Floor (s a : ℝ) : Prop :=
  0 < a ∧ ∃ p₀, ∀ p ≥ p₀, ∃ k₀, ∀ k ≥ k₀, ∀ P : ℕ, 3 ≤ P →
    SeedAt (wilsonFamily C) k p P s → ((C.S.denominator k).val:ℝ)*a < (P:ℝ)

theorem row_mono {s t v : ℝ} (ht : t ≤ v) {k p : ℕ} (h : SeedRow (wilsonFamily C) s t k p) :
    SeedRow (wilsonFamily C) s v k p := by
  obtain ⟨P,hP,hc,h⟩ := h
  exact ⟨P,hP,hc.trans (mul_le_mul_of_nonneg_left ht (by positivity)),h⟩

theorem of_tail {s a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ p in atTop, ∀ᶠ k in atTop, ¬ SeedRow (wilsonFamily C) s a k p) :
    Floor C s a := by
  obtain ⟨p₀,hp⟩ := eventually_atTop.1 h
  refine ⟨ha,p₀,fun p hpp => ?_⟩
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 (hp p hpp)
  refine ⟨k₀,fun k hkk P hP hs => ?_⟩
  exact lt_of_not_ge fun hc => hk k hkk ⟨P,hP,hc,hs⟩

theorem incompatible {s a T : ℝ} (h : Floor C s a) (hh : SeedOften (wilsonFamily C) s T) :
    a < T := by
  obtain ⟨_,p₀,hp⟩ := h
  obtain ⟨p,hpp,hk⟩ := frequently_atTop.mp hh.2 p₀
  obtain ⟨k₀,h₀⟩ := hp p hpp
  obtain ⟨k,hkk,P,hP,hc,hs⟩ := frequently_atTop.mp hk k₀
  have he := h₀ k hkk P hP hs
  change _ ≤ ((C.S.denominator k).val:ℝ)*T at hc
  exact lt_of_mul_lt_mul_left (he.trans_le hc) (by positivity)

/-- If such a sequence could probe arbitrarily small physical times, the
same visible trace would have to live above every finite energy. -/
theorem physical_floor (a : Fraction.GroupData g) (ht : SeesTrace C) :
    ∃ b, Floor C (1/18) b := by
  suffices hh : ∃ t : ℝ, 0 < t ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop,
      ¬ SeedRow (wilsonFamily C) (1/18) t k p by
    obtain ⟨t,hp,he⟩ := hh
    exact ⟨t,of_tail C hp he⟩
  apply floor_of_selected (R := SeedRow (wilsonFamily C) (1/18)) (fun h => row_mono C h)
  intro u
  obtain ⟨v,f,S,F,L,O,hv⟩ := ht u
  obtain ⟨B,hB,hmax⟩ := finite_ceiling C F L hv
  let c := (4/3:ℝ)^13
  let T := Real.log 360 / (c*B)
  have hc : 0 < c := by unfold c; positivity
  have hl : 0 < Real.log 360 := Real.log_pos (by norm_num)
  have hT : 0 < T := div_pos hl (mul_pos hc hB)
  refine ⟨v,T,hT,fun h => ?_⟩
  have hg := Fraction.gaps C a F L _ O (lt_trans (by norm_num) Center.log_lower)
    Fraction.cert18 (by norm_num) (by norm_num) (K := 360) (by norm_num) (by norm_num) hT h
  have he : Real.log 360 / Fraction.cap 13 T = B := by
    change Real.log 360 / (c * (Real.log 360 / (c*B))) = B
    field_simp
  exact (hmax _ hg).ne he

#print axioms visible_of_limit
#print axioms incompatible
#print axioms physical_floor
end YangMills.PurityGap.ProbeGap
