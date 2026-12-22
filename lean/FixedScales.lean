import ScaleSaturation

/-! Equivalent formulations of the *existence* of a successful budget.
The physical period can be fixed to an integer, independent of both indices.
The comparison and its converse retain the two nested limit orders. -/
noncomputable section
namespace YangMills.PurityGap.Saturation
open Filter YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {g : GaugeGroup} (W : WilsonFamily g)

def length (m k : ℕ) := (W.denominator k).val * m

def Fixed (s : ℝ) (m k p : ℕ) := SeedAt W k p (length W m k) s

def Beyond (s : ℝ) (m k p : ℕ) :=
  ∀ Q : ℕ, length W m k ≤ Q → SeedAt W k p Q s

def UniformFixed (s : ℝ) :=
  ∃ m : ℕ, 3 ≤ m ∧ ∀ᶠ p in atTop, ∀ᶠ k in atTop, Fixed W s m k p

def RecurrentFixed (s : ℝ) :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ᶠ p in atTop, ∃ᶠ k in atTop, Fixed W s m k p

theorem row_fixed {s : ℝ} {m k p : ℕ} (hm : 3 ≤ m) (h : Fixed W s m k p) :
    SeedRow W s (m:ℝ) k p :=
  ⟨_,hm.trans (Nat.le_mul_of_pos_left _ (W.denominator k).pos),
    (Nat.cast_mul _ _).le,h⟩

theorem uniform {s : ℝ} (h : UniformFixed W s) : ∃ T, SeedAlong W s T := by
  obtain ⟨m,hm,hu⟩ := h
  obtain ⟨p₀,hp⟩ := eventually_atTop.1 hu
  refine ⟨(m:ℝ),by exact_mod_cast (show 0 < m by omega),p₀,fun p hpp => ?_⟩
  exact eventually_atTop.1 ((hp p hpp).mono fun _ => row_fixed W hm)

theorem recurrent {s : ℝ} (h : RecurrentFixed W s) : ∃ T, SeedOften W s T := by
  obtain ⟨m,hm,hu⟩ := h
  exact ⟨(m:ℝ),by exact_mod_cast (show 0 < m by omega),
    hu.mono fun _ hp => hp.mono fun _ => row_fixed W hm⟩

theorem saturate (hb : ∀ k p, 0 ≤ W.beta k p) (T : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℕ, 3 ≤ r ∧ ∀ {k p : ℕ}, SeedRow W (1/4097) T k p → Beyond W s r k p := by
  obtain ⟨m,hm,he⟩ := error_lt hs
  obtain ⟨b,hb'⟩ := exists_nat_gt (2*(m:ℝ)*T)
  let r := max 3 b
  have hr : 2*(m:ℝ)*T ≤ r := hb'.le.trans (by exact_mod_cast (le_max_right 3 b))
  refine ⟨r, le_max_left _ _,?_⟩
  rintro k p ⟨P,hP,hcap,h⟩ Q hlo
  have hl : 2*m*P ≤ length W r k := by
    have hh : 2*(m:ℝ)*P ≤ ((W.denominator k).val:ℝ)*r := calc
      _ ≤ 2*(m:ℝ)*(((W.denominator k).val:ℝ)*T) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = ((W.denominator k).val:ℝ) * (2*(m:ℝ)*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
    unfold length
    exact_mod_cast hh
  obtain ⟨a,b,hq⟩ := propagate W (hb k p) hP ((seed_iff W _ _ _).mp h) hm (hl.trans hlo)
  exact ⟨a,b,hq.trans he.le⟩

theorem uniform_tail (hb : ∀ k p, 0 ≤ W.beta k p) :
    (∃ T, McircleAlong W T) ↔
    ∀ s : ℝ, 0 < s → ∃ m : ℕ, 3 ≤ m ∧
      ∀ᶠ p in atTop, ∀ᶠ k in atTop, Beyond W s m k p := by
  constructor
  · rintro ⟨T,h⟩ s hs
    obtain ⟨m,hm,he⟩ := saturate W hb T hs
    obtain ⟨_,p₀,hp⟩ := (along_iff W _).mpr h
    refine ⟨m,hm,eventually_atTop.2 ⟨p₀,fun p hpp => ?_⟩⟩
    exact (eventually_atTop.2 (hp p hpp)).mono fun _ hh => he hh
  · intro h
    obtain ⟨m,hm,he⟩ := h (1/4097) (by norm_num)
    obtain ⟨T,hT⟩ := uniform W (s := 1/4097)
      ⟨m,hm,he.mono fun _ hh => hh.mono fun _ hu => hu _ le_rfl⟩
    exact ⟨T,(along_iff W _).mp hT⟩

theorem recurrent_tail (hb : ∀ k p, 0 ≤ W.beta k p) :
    (∃ T, SeedOften W (1/4097) T) ↔
    ∀ s : ℝ, 0 < s → ∃ m : ℕ, 3 ≤ m ∧
      ∃ᶠ p in atTop, ∃ᶠ k in atTop, Beyond W s m k p := by
  constructor
  · rintro ⟨T,_,h⟩ s hs
    obtain ⟨m,hm,he⟩ := saturate W hb T hs
    exact ⟨m,hm,h.mono fun _ hh => hh.mono fun _ h' => he h'⟩
  · intro h
    obtain ⟨m,hm,he⟩ := h (1/4097) (by norm_num)
    exact recurrent W ⟨m,hm,he.mono fun _ hh => hh.mono fun _ hu => hu _ le_rfl⟩

#print axioms saturate
#print axioms uniform_tail
#print axioms recurrent_tail
end YangMills.PurityGap.Saturation
