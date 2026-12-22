import ExchangeThreshold
import GibbsWilson

/-! A criterion entirely in terms of normalized Wilson action expectations
at finitely many couplings for each witness. The same quantifiers over
volumes and cutoffs remain. The expectations must themselves be certified. -/
noncomputable section
namespace YangMills.PurityGap.Gibbs
open MeasureTheory Filter YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

/-- A conservative number of subdivisions. A smaller depth is allowed if
its actual upper estimate is sufficiently strong. -/
def depth (β : ℝ) (P : ℕ) : ℕ := ⌊19200 * β * (P:ℝ)^4⌋₊ + 1

theorem depth_pos (β : ℝ) (P : ℕ) : 0 < depth β P := Nat.succ_pos _

theorem depth_ok (μ : Measure g.image) [IsProbabilityMeasure μ]
    (P : ℕ) [NeZero P] [NeZero (2*P)] {β : ℝ} (hb : 0 ≤ β) :
    hi μ P β (depth β P) < psi μ P β + 1/50 := by
  have hn := depth_pos β P
  have hh : 19200 * β * (P:ℝ)^4 < (depth β P:ℝ) := by
    unfold depth
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hw : hi μ P β (depth β P) - lo μ P β (depth β P) < 1/50 := by
    apply lt_of_le_of_lt (wilson_width μ P hb hn)
    rw [div_lt_iff₀ (by exact_mod_cast hn)]
    linarith only [hh]
  linarith only [hw,(wilson_bracket μ P β hn).1]

variable (C : WilsonFamily g)

def GridRow (T : ℝ) (k p : ℕ) : Prop :=
  ∃ P : ℕ, 3 ≤ P ∧ (P:ℝ) ≤ ((C.denominator k).val:ℝ)*T ∧
    ∃ (_ : NeZero P) (_ : NeZero (2*P)) (n : ℕ),
      0 < n ∧ n ≤ depth (C.beta k p) P ∧ hi C.haar P (C.beta k p) n < 1/44

def GridAlong (T : ℝ) : Prop :=
  0 < T ∧ ∃ p₀, ∀ p ≥ p₀, ∃ k₀, ∀ k ≥ k₀, GridRow C T k p

def GridOften (T : ℝ) : Prop :=
  0 < T ∧ ∃ᶠ p in atTop, ∃ᶠ k in atTop, GridRow C T k p

theorem grid_of_seed {T : ℝ} {k p : ℕ} (hb : 0 ≤ C.beta k p)
    (h : SeedRow C (1/4097) T k p) : GridRow C T k p := by
  letI : IsProbabilityMeasure C.haar := C.probability
  obtain ⟨P,hP,hcap,_,_,hp⟩ := h
  change psi C.haar P (C.beta k p) ≤ 1/4097 at hp
  exact ⟨P,hP,hcap,inferInstance,inferInstance,_,depth_pos _ _,le_rfl,
    by linarith only [hp,depth_ok C.haar P hb]⟩

theorem seed_of_grid {T : ℝ} {k p : ℕ}
    (h : GridRow C T k p) : SeedRow C (1/44) T k p := by
  letI : IsProbabilityMeasure C.haar := C.probability
  obtain ⟨P,hP,hcap,_,_,n,hn,_,hi'⟩ := h
  exact ⟨P,hP,hcap,inferInstance,inferInstance,
    (wilson_bracket C.haar P (C.beta k p) hn).2.trans hi'.le⟩

theorem along {T : ℝ} (h : GridAlong C T) : SeedAlong C (1/44) T := by
  obtain ⟨ht,p₀,hp⟩ := h
  refine ⟨ht,p₀,fun p hpp => ?_⟩
  obtain ⟨k₀,hk⟩ := hp p hpp
  exact ⟨k₀,fun k hkk => seed_of_grid C (hk k hkk)⟩

theorem often {T : ℝ} (h : GridOften C T) : SeedOften C (1/44) T :=
  ⟨h.1,h.2.mono fun _ h' => h'.mono fun _ => seed_of_grid C⟩

/-- Two directions with different time caps. Existence of a finite cap is
equivalent. This does not claim that either cap exists. -/
theorem exists_cap_iff (hb : ∀ k p, 0 ≤ C.beta k p) :
    (∃ t₀, McircleAlong C t₀) ↔ ∃ T, GridAlong C T := by
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨ht,p₀,hp⟩ := (along_iff C T).mpr h
    refine ⟨T,ht,p₀,fun p hpp => ?_⟩
    obtain ⟨k₀,hk⟩ := hp p hpp
    exact ⟨k₀,fun k hkk => grid_of_seed C (hb k p) (hk k hkk)⟩
  · rintro ⟨T,h⟩
    exact ⟨256*T,threshold44 C hb (along C h)⟩

theorem exists_often_iff (hb : ∀ k p, 0 ≤ C.beta k p) :
    (∃ t₀, SeedOften C (1/4097) t₀) ↔ ∃ T, GridOften C T := by
  constructor
  · rintro ⟨T,ht,h⟩
    exact ⟨T,ht,h.mono fun p hp => hp.mono fun k => grid_of_seed C (hb k p)⟩
  · rintro ⟨T,h⟩
    exact ⟨_,amplifyOften C cert44 hb (often C h)⟩

#print axioms depth_ok
#print axioms grid_of_seed
#print axioms seed_of_grid
#print axioms along
#print axioms often
#print axioms exists_cap_iff
#print axioms exists_often_iff
end YangMills.PurityGap.Gibbs
