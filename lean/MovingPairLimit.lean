import TranslatedPair

noncomputable section
namespace YM.Extraction.MovingTest
open Set Filter Function Lattice MeasureTheory Table.Pairing Word
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
variable {G : Gauge} {R : Register G} {a : Axis}

def sweep (Q : Table.PastTest R a) (s δ : ℝ) : Set (Points Q.n) :=
  (fun z : ℝ × Points Q.n => shift a z.1 z.2) '' (Icc s (s+δ) ×ˢ tsupport Q.f)

def jointSweep (Q W : Table.PastTest R a) (r s δ : ℝ) : Set (Points (Q.n+W.n)) :=
  (fun z : Points Q.n × Points W.n => closedUp a z.1 z.2) '' (sweep Q r δ ×ˢ sweep W s δ)

lemma sweep_compact (Q : Table.PastTest R a) (s δ : ℝ) : IsCompact (sweep Q s δ) := by
  unfold sweep
  apply (isCompact_Icc.prod Q.f.hasCompactSupport).image
  unfold shift
  fun_prop

theorem jointSweep_compact (Q W : Table.PastTest R a) (r s δ : ℝ) :
    IsCompact (jointSweep Q W r s δ) := by
  unfold jointSweep
  exact ((sweep_compact Q r δ).prod (sweep_compact W s δ)).image (pairIso a).symm.continuous

private theorem sweep_positive (Q : Table.PastTest R a) (s δ : ℝ) (hs : 0 ≤ s)
    {x : Points Q.n} (hx : x ∈ sweep Q s δ) : single x a := by
  obtain ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩ := hx
  have ht0 : 0 ≤ t := hs.trans ht.1
  have H := stays Q hy
  refine ⟨?_,?_⟩
  · intro i j h
    apply H.1
    exact add_right_cancel (show y i + t • basis a = y j + t • basis a from h)
  · intro i
    rw [shift_time]
    exact add_pos_of_pos_of_nonneg (H.2 i) ht0

theorem jointSweep_separated (Q W : Table.PastTest R a) (r s δ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    jointSweep Q W r s δ ⊆ conf (Q.n+W.n) := by
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  exact spans (sweep_positive Q r δ hr hx) (sweep_positive W s δ hs hy)

theorem jointSweep_contains (Q W : Table.PastTest R a) (r s δ : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : u ∈ Icc r (r+δ)) (hs : v ∈ Icc s (s+δ)) :
    tsupport (withOther (translated Q u hu) (translated W v hv)) ⊆ jointSweep Q W r s δ := by
  intro x hx
  have hh := forward (translated Q u hu) (translated W v hv) hx
  obtain ⟨z,hz,ez⟩ := support_asImage Q u hu hh.1
  obtain ⟨w,hw,ew⟩ := support_asImage W v hv hh.2
  exact ⟨pairIso a x,
    ⟨⟨(u,z),⟨hr,hz⟩,ez⟩,⟨(v,w),⟨hs,hw⟩,ew⟩⟩,
    (pairIso (n := Q.n) (m := W.n) a).symm_apply_apply x⟩

variable (C : Family G)

def pairedRead (N p : ℕ) (Q W : Table.PastTest C.book a) : ℂ :=
  Order.smears C N p (tied Q.v W.v a) (withOther Q W)

/-- On the fixed-p row, the same native finite reads converge after replacing
either or both supports by real-cover translates approaching their fixed times.
The error was bounded before using any ordered limits. -/
theorem movingPair_row (f : Order) (p : ℕ) (B : Bound C f)
    (Q W : Table.PastTest C.book a) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u v : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (Ur : Tendsto u atTop (𝓝 r)) (Vs : Tendsto v atTop (𝓝 s))
    {δ : ℝ}
    (hwin : ∀ᶠ j : ℕ in atTop, u j ∈ Icc r (r+δ) ∧ v j ∈ Icc s (s+δ))
    (hδ : 0 ≤ δ) (hcell : jointSweep Q W r s δ ⊆ Inside C.S p (Q.n+W.n))
    {L : ℂ}
    (hfixed : Tendsto (fun j => pairedRead C (f.mesh j) p (translated Q r hr) (translated W s hs)) atTop (𝓝 L)) :
    Tendsto (fun j => pairedRead C (f.mesh j) p (translated Q (u j) (hu j)) (translated W (v j) (hv j)))
      atTop (𝓝 L) := by
  obtain ⟨A,hA,hest⟩ := pairEstimate Q W
  let w (j : ℕ) := withOther (translated Q (u j) (hu j)) (translated W (v j) (hv j))
  let t := withOther (translated Q r hr) (translated W s hs)
  let ε (j : ℕ) := A * (|u j-r| + |v j-s|)
  have hp : ∀ᶠ j : ℕ in atTop, ∀ x, w j x ≠ t x → x ∈ jointSweep Q W r s δ := by
    filter_upwards [hwin] with j hj x h
    by_cases hw : w j x = 0
    · have ht : t x ≠ 0 := by intro hh; exact h (hw.trans hh.symm)
      exact jointSweep_contains Q W r s δ hr hs ⟨le_rfl,by linarith⟩ ⟨le_rfl,by linarith⟩
        (subset_closure ht)
    exact jointSweep_contains Q W r s δ (hu j) (hv j) hj.1 hj.2 (subset_closure hw)
  have ha : Tendsto ε atTop (𝓝 0) := by
    unfold ε
    simpa only [sub_self,abs_zero,add_zero,mul_zero] using
      (((Ur.sub_const r).abs.add (Vs.sub_const s).abs).const_mul A)
  exact row_read C f p B (tied Q.v W.v a) (jointSweep_compact Q W r s δ)
    hcell (jointSweep_separated Q W r s δ hr hs) t w ε (fun _ => by dsimp [ε]; positivity)
    (fun j x => hest (u j) r (v j) s (hu j) hr (hv j) hs x) hp ha hfixed

/-- A literal ordered limit: first j on one fixed-p row, then the native period
subsequence with its original row limit function. -/
theorem movingPair_ordered (f : Order) (T : Table C.book) (E : f.Ordered C T) (B : Bound C f)
    (Q W : Table.PastTest C.book a) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u v : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (Ur : Tendsto u atTop (𝓝 r)) (Vs : Tendsto v atTop (𝓝 s)) {δ : ℝ}
    (hwin : ∀ᶠ j : ℕ in atTop, u j ∈ Icc r (r+δ) ∧ v j ∈ Icc s (s+δ)) (hδ : 0 ≤ δ) :
    (∀ᶠ k : ℕ in atTop, jointSweep Q W r s δ ⊆ Inside C.S (f.per k) (Q.n+W.n)) ∧
    ∃ ℓ : ℕ → ℂ,
      (∀ p : ℕ, jointSweep Q W r s δ ⊆ Inside C.S p (Q.n+W.n) →
        Tendsto (fun j => pairedRead C (f.mesh j) p (translated Q (u j) (hu j)) (translated W (v j) (hv j)))
          atTop (𝓝 (ℓ p))) ∧
      Tendsto (fun k => ℓ (f.per k)) atTop
        (𝓝 ((withOther (translated Q r hr) (translated W s hs)).applyTo (fun x => T.read x (tied Q.v W.v a)))) := by
  obtain ⟨_,ℓ,hrow,hlim⟩ := E.reads (Q.n+W.n) (tied Q.v W.v a)
    (withOther (translated Q r hr) (translated W s hs))
  refine ⟨f.per.cofinal.eventually (room C.S (jointSweep_compact Q W r s δ)),ℓ,?_,hlim⟩
  intro p hp
  apply movingPair_row C f p B Q W hr hs u v hu hv Ur Vs hwin hδ hp
  exact hrow p ((jointSweep_contains Q W r s δ hr hs ⟨le_rfl,by linarith⟩ ⟨le_rfl,by linarith⟩).trans hp)

end YM.Extraction.MovingTest
#print axioms YM.Extraction.MovingTest.jointSweep_separated
#print axioms YM.Extraction.MovingTest.movingPair_row
#print axioms YM.Extraction.MovingTest.movingPair_ordered
