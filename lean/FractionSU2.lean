import CenterSU2
import RateSU2
import PhysicalFloor

/-! The two-sided question on a single concrete SU(2) family. A positive
physical floor is proved. A finite upper time budget is the open input. -/
noncomputable section
namespace YangMills.PurityGap.SU2
open YM YM.Extraction YM.EveryPhase Filter
open YangMills.PurityGap.Rows YangMills.PurityGap.Exchange YangMills.PurityGap.ProbeGap
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
variable (C : Family YangMills.su2.core) {S : Table C.book} {f : Order}

def groupData : Fraction.GroupData YangMills.su2 :=
  ⟨GaugeGroup.coreSimple YangMills.su2Simple,Center.defining,Center.minus,
    Center.defining_minus,Center.minus_central⟩

theorem sees (hc : Context C) : SeesTrace (g := YangMills.su2) C := by
  intro u
  let p : Order := ⟨Sequence.full, u⟩
  obtain ⟨q,S,F,L,ho,⟨Q,hp⟩,_,_,_⟩ := hc.2.2.2 p
  refine ⟨q.per,p.refine q,S,F,L,ho,?_⟩
  exact visible_of_limit (g := YangMills.su2) C F
    hp.nonfree.amplitudePositive hp.nonfree.shortDistance

theorem floor18 (hc : Context C) : ∃ b, Floor (g := YangMills.su2) C (1/18) b :=
  physical_floor C groupData (sees C hc)

theorem everyPhase18 (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : SeedAlong (wilsonFamily (g := YangMills.su2) C) (1/18) T) :
    Gap (g := YangMills.su2) C L (Real.log 360 / Fraction.cap 13 T) :=
  Fraction.gap18 C groupData F L h

theorem faster (F : Spec.Final C f S) (L : Almanac F) {T : ℝ}
    (h : McircleAlong (wilsonFamily (g := YangMills.su2) C) T) :
    Gap (g := YangMills.su2) C L (Real.log 780000 / Fraction.cap 3 T) :=
  Fraction.gap_original C groupData F L h

theorem gain (T : ℝ) (ht : 0 < T) :
    8 * (Real.log (63/32:ℝ) / T) < Real.log 780000 / Fraction.cap 3 T := by
  have ha := Real.log_lt_log (by norm_num : (0:ℝ) < 63/32)
    (by norm_num : (63:ℝ)/32 < 2)
  have hb := Real.log_lt_log (by norm_num : (0:ℝ) < 2^19)
    (by norm_num : (2:ℝ)^19 < 780000)
  rw [Real.log_pow] at hb
  norm_num at hb
  have he : 8 * Real.log (63/32:ℝ) * ((4:ℝ)/3)^3 < Real.log 780000 := by
    linarith only [ha,hb,Real.log_pos (by norm_num : (1:ℝ) < 2)]
  rw [lt_div_iff₀ (Fraction.cap_pos _ ht),Fraction.cap]
  exact lt_of_eq_of_lt (by field_simp) he

theorem selected18 (hc : Context C) {T : ℝ}
    (h : SeedOften (wilsonFamily (g := YangMills.su2) C) (1/18) T) :
    SelectedGap C (Real.log 360 / Fraction.cap 13 T) := by
  obtain ⟨ht,hp⟩ := h
  obtain ⟨u,hu⟩ := selectVolumes hp
  let p : Order := ⟨Sequence.full, u⟩
  obtain ⟨q,S,F,L,ho,hpr,hn,hv,hw⟩ := hc.2.2.2 p
  exact ⟨p.refine q,S,F,L,ho,hpr,hn,hv,hw,
    Fraction.gaps C groupData F L _ ho (lt_trans (by norm_num) Center.log_lower)
      Fraction.cert18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht (hu q.per)⟩

/-- The selected family and b are fixed before the open hypothesis.
Every successful cap exceeds b. This asserts neither a successful cap
nor a value of the spectral mass. -/
theorem physical_reduction :
    ∃ (D : Family YangMills.su2.core) (b : ℝ), Context D ∧
      Floor (g := YangMills.su2) D (1/18) b ∧
      ∀ T : ℝ, SeedOften (wilsonFamily (g := YangMills.su2) D) (1/18) T →
        b < T ∧ SelectedGap D (Real.log 360 / Fraction.cap 13 T) := by
  obtain ⟨D,hD⟩ := context_exists
  obtain ⟨b,hb⟩ := floor18 D hD
  exact ⟨D,b,hD,hb,fun _ h => ⟨incompatible (g := YangMills.su2) D hb h,selected18 D hD h⟩⟩

#print axioms groupData
#print axioms sees
#print axioms floor18
#print axioms everyPhase18
#print axioms faster
#print axioms gain
#print axioms selected18
#print axioms physical_reduction
end YangMills.PurityGap.SU2
