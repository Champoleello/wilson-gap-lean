import FractionLarge
import RateEndpoint
import CenterEscape

/-! Uniformity and both ordered cofinal limits. Only the necessary lower
bound on the witness length uses the assumptions on the centre. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open Filter YM YM.Extraction YM.EveryPhase
open YangMills.PurityGap.Exchange YangMills.PurityGap.Rows
open YangMills.PurityGap.Packet5.NativeMcircleBudget
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
variable {g : GaugeGroup} (C : Family g.core) {S : Table C.book} {f : Order}

/-- Only algebraic data and simplicity of the gauge group. -/
structure GroupData (g : GaugeGroup) where
  simple : g.core.Simple
  rep : g.image →* Center.Mat
  z : g.image
  image : rep z = -1
  central : ∀ a, Commute z a

def cap (n : ℕ) (T : ℝ) : ℝ := (4/3:ℝ)^n*T

theorem cap_pos (n : ℕ) {T : ℝ} (ht : 0 < T) : 0 < cap n T := by
  unfold cap
  positivity

theorem refine_row (a : GroupData g) (H : C.Makes) {s T y : ℝ} {n : ℕ}
    (hs : s < Real.log 2) (cert : Certified s n y) (hy : y ≤ 1/8194) :
    ∀ᶠ k in atTop, ∀ p, SeedRow (wilsonFamily C) s T k p →
      Rate.Initial (wilsonFamily C) y (cap n T) k p ∧
        SeedRow (wilsonFamily C) (1/4097) (cap n T) k p := by
  obtain ⟨N,hN⟩ := finite cert hy
  obtain ⟨K,hK⟩ := Center.escape C a.simple H a.rep a.z a.image a.central hs N
  filter_upwards [eventually_ge_atTop K] with k hk
  rintro p ⟨P,hP,hc,h⟩
  exact hN _ k p P T (beta_nonneg C H k p) hP (hK k hk p P (by omega) h).le hc h

theorem uniform18 (a : GroupData g) (H : C.Makes) {T : ℝ}
    (h : SeedAlong (wilsonFamily C) (1/18) T) :
    McircleAlong (wilsonFamily C) (cap 13 T) := by
  have he := refine_row C a H (T := T) (lt_trans (by norm_num : (1:ℝ)/18 < 1/2)
    Center.log_lower) cert18 (by norm_num)
  obtain ⟨k₁,h₁⟩ := eventually_atTop.1 he
  rw [← along_iff]
  obtain ⟨ht,p₀,hp⟩ := h
  refine ⟨cap_pos _ ht,p₀,fun p hpp => ?_⟩
  obtain ⟨k₀,hk⟩ := hp p hpp
  refine ⟨max k₀ k₁,fun k hkk => ?_⟩
  exact (h₁ k ((le_max_right _ _).trans hkk) p (hk k ((le_max_left _ _).trans hkk))).2

theorem often18 (a : GroupData g) (H : C.Makes) {T : ℝ}
    (h : SeedOften (wilsonFamily C) (1/18) T) :
    SeedOften (wilsonFamily C) (1/4097) (cap 13 T) := by
  have he := refine_row C a H (T := T) (lt_trans (by norm_num : (1:ℝ)/18 < 1/2)
    Center.log_lower) cert18 (by norm_num)
  exact ⟨cap_pos _ h.1,h.2.mono fun p hp =>
    (hp.and_eventually he).mono fun _ hh => (hh.2 p hh.1).2⟩

theorem gaps (a : GroupData g) (F : Spec.Final C f S) (L : Almanac F)
    (u : Order) (O : u.Ordered C S) {s T y K : ℝ} {n : ℕ}
    (hs : s < Real.log 2) (cert : Certified s n y) (hy : 0 ≤ y) (hu : y ≤ 1/8194)
    (hk : 1 < K) (hr : 66*y < 1/K) (ht : 0 < T)
    (h : Often u (SeedRow (wilsonFamily C) s T)) :
    Gap C L (Real.log K / cap n T) := by
  have he := u.mesh.cofinal.eventually (refine_row C a F.room.cutoff (T := T) hs cert hu)
  apply Rate.gaps C F L u O hk (cap_pos _ ht) hy (hu.trans (by norm_num)) hr
  exact h.mono fun i hi => (hi.and_eventually he).mono fun _ hj => (hj.2 (u.per i) hj.1).1

theorem gap18 (a : GroupData g) (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily C) (1/18) T) :
    Gap C L (Real.log 360 / cap 13 T) :=
  gaps C a F L f F.room.ordered (lt_trans (by norm_num) Center.log_lower)
    cert18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1
    (Rate.hits_of_along C f h)

theorem gap44 (a : GroupData g) (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily C) (1/44) T) :
    Gap C L (Real.log 220 / cap 5 T) :=
  gaps C a F L f F.room.ordered (lt_trans (by norm_num) Center.log_lower)
    Fraction.cert44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1
    (Rate.hits_of_along C f h)

theorem gap_original (a : GroupData g) (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : McircleAlong (wilsonFamily C) T) :
    Gap C L (Real.log 780000 / cap 3 T) :=
  gaps C a F L f F.room.ordered (lt_trans (by norm_num) Center.log_lower)
    cert4097 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1
    (Rate.hits_of_along C f ((along_iff _ _).mpr h))

#print axioms refine_row
#print axioms uniform18
#print axioms often18
#print axioms gaps
#print axioms gap18
#print axioms gap44
#print axioms gap_original
end YangMills.PurityGap.Fraction
