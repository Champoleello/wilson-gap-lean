import MovingTestEstimate
import YM.Extraction.Pairs
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace YM.Extraction.MovingTest
open Set Filter Function Lattice MeasureTheory Table.Pairing Word
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
variable {G : Gauge} {R : Register G} {a : Axis}

def direction (a : Axis) (n : ℕ) : Points n := points fun _ => basis a

def shift (a : Axis) {n : ℕ} (s : ℝ) (x : Points n) : Points n := x+s • direction a n

@[simp] theorem shift_at {n : ℕ} (a : Axis) (s : ℝ) (x : Points n) (i : Fin n) :
    shift a s x i = x i + s • basis a := rfl

@[simp] theorem shift_time {n : ℕ} (a : Axis) (s : ℝ) (x : Points n) (i : Fin n) :
    shift a s x i a = x i a + s := by simp

@[simp] theorem shift_inv {n : ℕ} (a : Axis) (s : ℝ) (x : Points n) :
    shift a s (shift a (-s) x) = x := by simp [shift,add_assoc]

lemma shift_contDiff {n : ℕ} (a : Axis) (s : ℝ) :
    ContDiff ℝ ∞ (shift (n := n) a s) := by unfold shift; fun_prop

lemma shiftedSupport {n : ℕ} (t : Test n) (a : Axis) (s : ℝ) :
    tsupport (fun x => t (shift a (-s) x)) ⊆ shift a (-s) ⁻¹' tsupport t :=
  closure_minimal (fun _ hx => subset_closure hx)
    ((isClosed_tsupport _).preimage (shift_contDiff a (-s)).continuous)

def translated (Q : Table.PastTest R a) (s : ℝ) (hs : 0 ≤ s) : Table.PastTest R a where
  n := Q.n
  v := Q.v
  f := ⟨fun x => Q.f (shift a (-s) x), Q.f.contDiff.comp (shift_contDiff a (-s)),
    by
      have hh := (Homeomorph.addRight ((-s) • direction a Q.n)).isCompact_preimage.2 Q.f.hasCompactSupport
      exact hh.of_isClosed_subset (isClosed_tsupport _) (shiftedSupport Q.f a s),
    by
      intro x hx i j h
      have H := Q.f.tsupport_subset (shiftedSupport Q.f a s hx)
      apply H
      exact congrArg (fun y : E4 => y + ((-s) • basis a)) h⟩
  past := by
    intro x hx i
    have H := Q.past _ (shiftedSupport Q.f a s hx) i
    rw [shift_time] at H
    exact (by linarith : 0 < x i a)

@[simp] theorem translated_apply (Q : Table.PastTest R a) (s : ℝ) (hs : 0 ≤ s)
    (x : Points Q.n) : (translated Q s hs).f x = Q.f (shift a (-s) x) := rfl

lemma support_asImage (Q : Table.PastTest R a) (s : ℝ) (hs : 0 ≤ s) :
    tsupport (translated Q s hs).f ⊆ shift a s '' tsupport Q.f := by
  intro x hx
  exact ⟨shift a (-s) x,shiftedSupport Q.f a s hx,shift_inv a s x⟩

private lemma lipschitzTest {n : ℕ} (t : Test n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖t x-t y‖ ≤ L*‖x-y‖ := by
  have hc : Continuous (fderiv ℝ (t : Points n → ℂ)) :=
    t.contDiff.continuous_fderiv (by simp)
  obtain ⟨D,hD⟩ := hc.bounded_above_of_compact_support (t.hasCompactSupport.fderiv ℝ)
  refine ⟨D,(norm_nonneg _).trans (hD 0),fun x y => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => t.contDiff.differentiable (by simp) z) (fun z _ => hD z) convex_univ
    (mem_univ y) (mem_univ x)

lemma translationError (Q : Table.PastTest R a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r s (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Points Q.n),
      ‖(translated Q r hr).f x-(translated Q s hs).f x‖ ≤ L*|r-s| := by
  obtain ⟨L,hL,h⟩ := lipschitzTest Q.f
  refine ⟨L*‖direction a Q.n‖,mul_nonneg hL (norm_nonneg _),fun r s hr hs x => ?_⟩
  simp only [translated_apply]
  refine (h _ _).trans_eq ?_
  have e : shift a (-r) x-shift a (-s) x = (s-r) • direction a Q.n := by
    simp only [shift,add_sub_add_left_eq_sub,← sub_smul]; congr 1; ring
  rw [e,norm_smul,Real.norm_eq_abs,abs_sub_comm, mul_assoc]
  ring

/-- Two independent moves, with the original conjoined token list. -/
theorem pairEstimate (Q W : Table.PastTest R a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r s u v (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (x : Points (Q.n+W.n)),
      ‖withOther (translated Q r hr) (translated W u hu) x -
        withOther (translated Q s hs) (translated W v hv) x‖ ≤ L*(|r-s|+|u-v|) := by
  obtain ⟨A,hA,hq⟩ := translationError Q
  obtain ⟨B,hB,hw⟩ := translationError W
  obtain ⟨U,hU,hU'⟩ := Order.testSup Q.f
  obtain ⟨V,hV,hV'⟩ := Order.testSup W.f
  refine ⟨max (A*V) (U*B), (mul_nonneg hA hV).trans (le_max_left ..), ?_⟩
  intro r s u v hr hs hu hv x
  let qr := (translated Q r hr).f (earlier a x)
  let qs := (translated Q s hs).f (earlier a x)
  let wu := (translated W u hu).f (after x)
  let wv := (translated W v hv).f (after x)
  change ‖star qr*wu-star qs*wv‖ ≤ _
  rw [show star qr*wu-star qs*wv = star (qr-qs)*wu+star qs*(wu-wv) by rw [star_sub]; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  have h1 := mul_le_mul (hq r s hr hs (earlier a x))
    (hV' (shift a (-u) (after x))) (norm_nonneg _) (mul_nonneg hA (abs_nonneg _))
  have h2 := mul_le_mul (hU' (shift a (-s) (earlier a x)))
    (hw u v hu hv (after (n := Q.n) (m := W.n) x)) (norm_nonneg _) hU
  change ‖qr-qs‖*‖wu‖ ≤ _ at h1
  change ‖qs‖*‖wu-wv‖ ≤ _ at h2
  refine (add_le_add h1 h2).trans ?_
  calc
    A * |r-s| * V+U*(B*|u-v|) = (A*V) * |r-s| + (U*B) * |u-v| := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

end YM.Extraction.MovingTest
#print axioms YM.Extraction.MovingTest.support_asImage
#print axioms YM.Extraction.MovingTest.translationError
#print axioms YM.Extraction.MovingTest.pairEstimate
