import ExchangeWilson

/-! Functional form of the improved finite input, with all geometric bounds. -/
noncomputable section
namespace YangMills.PurityGap.Exchange
open MeasureTheory Filter
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- Same normalized Haar, same coupling and same spatial side in both terms. -/
def SeedAt (k p P : ℕ) (s : ℝ) : Prop :=
  ∃ (_ : NeZero P) (_ : NeZero (2*P)),
    2 * Real.log (rectangularWilsonPartition g (2*P) P (C.beta k p) C.haar) -
      Real.log (rectangularWilsonPartition g (2*P) (2*P) (C.beta k p) C.haar) ≤ s

def SeedRow (s T : ℝ) (k p : ℕ) : Prop :=
  ∃ P : ℕ, 3 ≤ P ∧ (P:ℝ) ≤ ((C.denominator k).val : ℝ)*T ∧ SeedAt C k p P s

def SeedAlong (s T : ℝ) : Prop :=
  0 < T ∧ ∃ p₀, ∀ p ≥ p₀, ∃ k₀, ∀ k ≥ k₀, SeedRow C s T k p

/-- At fixed p take arbitrarily fine cutoffs, and require this for
arbitrarily large p. A single diagonal does not suffice. -/
def SeedOften (s T : ℝ) : Prop :=
  0 < T ∧ ∃ᶠ p in atTop, ∃ᶠ k in atTop, SeedRow C s T k p

theorem seed_iff (k p P : ℕ) :
    SeedAt C k p P (1/4097) ↔ McircleAt C k p P := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  constructor
  · rintro ⟨nz, nz', h⟩
    exact (McircleAt_iff_log C k p P
      (rectangularWilsonPartition_pos g _ _ _ _) (rectangularWilsonPartition_pos g _ _ _ _)).mpr h
  · rintro ⟨nz, nz', h⟩
    exact ⟨nz, nz', (logPurityIffCross
      (rectangularWilsonPartition_pos g (2*P) P (C.beta k p) C.haar)
      (rectangularWilsonPartition_pos g (2*P) (2*P) (C.beta k p) C.haar)).mpr h⟩

theorem along_iff (T : ℝ) : SeedAlong C (1/4097) T ↔ McircleAlong C T := by
  simp only [SeedAlong, SeedRow, seed_iff, McircleAlong]

/-- At one fixed coupling the new datum implies the old one after n doublings. -/
theorem amplify (k p P : ℕ) (hβ : 0 ≤ C.beta k p) (hP : 3 ≤ P)
    {s : ℝ} {n : ℕ} (cert : Certificate s n) (h : SeedAt C k p P s) :
    McircleAt C k p (2^n * P) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : C.haar.IsHaarMeasure := C.invariantHaar
  letI : C.haar.IsMulRightInvariant := publicHaar_rightInvariant g C.haar
  let t := P - 2
  have he : t + 2 = P := by dsimp [t]; omega
  rw [← he] at h ⊢
  obtain ⟨_,_,h⟩ := h
  have h₀ : defect C.haar (C.beta k p) hβ (aCube (aDouble t)) t ≤ s := by
    rw [defect_eq_log]; exact h
  have hh := recovered C.haar (C.beta k p) hβ t h₀ cert
  rw [defect_eq_log] at hh
  have hi : (aDouble^[n] t)+2 = 2^n*(t+2) := aLength_iterate t n
  rw [← hi, ← seed_iff]
  exact ⟨⟨by omega⟩,⟨by omega⟩,hh⟩

theorem amplifyRow {s T : ℝ} {n : ℕ} (cert : Certificate s n) {k p : ℕ}
    (hβ : 0 ≤ C.beta k p) (h : SeedRow C s T k p) :
    SeedRow C (1/4097) (2^n*T) k p := by
  obtain ⟨P,hP,hcap,hs⟩ := h
  refine ⟨2^n*P, hP.trans (Nat.le_mul_of_pos_left P (by positivity)), ?_,
    (seed_iff C _ _ _).mpr (amplify C k p P hβ hP cert hs)⟩
  push_cast
  calc
    _ ≤ (2:ℝ)^n * (((C.denominator k).val : ℝ)*T) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = _ := by ring

theorem amplifyAlong {s T : ℝ} {n : ℕ} (cert : Certificate s n)
    (hβ : ∀ k p, 0 ≤ C.beta k p) (h : SeedAlong C s T) :
    McircleAlong C (2^n*T) := by
  rw [← along_iff]
  obtain ⟨ht,p₀,hp⟩ := h
  refine ⟨by positivity, p₀, fun p hpp => ?_⟩
  obtain ⟨k₀,hk⟩ := hp p hpp
  exact ⟨k₀, fun k hkk => amplifyRow C cert (hβ k p) (hk k hkk)⟩

theorem amplifyOften {s T : ℝ} {n : ℕ} (cert : Certificate s n)
    (hβ : ∀ k p, 0 ≤ C.beta k p) (h : SeedOften C s T) :
    SeedOften C (1/4097) (2^n*T) := by
  obtain ⟨ht,hp⟩ := h
  exact ⟨by positivity, hp.mono fun p hpk =>
    hpk.mono fun k hkp => amplifyRow C cert (hβ k p) hkp⟩

theorem threshold44 {T : ℝ} (hβ : ∀ k p, 0 ≤ C.beta k p)
    (h : SeedAlong C (1/44) T) : McircleAlong C (256*T) := by
  simpa only [show (2:ℝ)^8 = 256 by norm_num] using amplifyAlong C cert44 hβ h

#print axioms seed_iff
#print axioms along_iff
#print axioms amplify
#print axioms amplifyRow
#print axioms amplifyAlong
#print axioms amplifyOften
#print axioms threshold44
end YangMills.PurityGap.Exchange
