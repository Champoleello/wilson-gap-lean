import TranslatedPair
import YM.Slice.Resident

noncomputable section
namespace YM.Extraction.ComposedMark
open Set Filter Function Lattice MeasureTheory Table.Pairing Word MovingTest Slice.Time
open scoped Topology ContDiff ComplexConjugate BigOperators
set_option autoImplicit false
variable {G : Gauge} (C : Family G) {a : Axis} {n N p : ℕ}

def shiftTest (t : Test n) (a : Axis) (s : ℝ) : Test n :=
  ⟨fun x => t (shift a (-s) x), t.contDiff.comp (shift_contDiff a (-s)),
    by
      have hh := (Homeomorph.addRight ((-s) • direction a n)).isCompact_preimage.2 t.hasCompactSupport
      exact hh.of_isClosed_subset (isClosed_tsupport _) (shiftedSupport t a s),
    by
      intro x hx i j h
      have H := t.tsupport_subset (shiftedSupport t a s hx)
      apply H
      exact congrArg (fun y : E4 => y + ((-s) • basis a)) h⟩

@[simp] theorem shiftTest_apply (t : Test n) (a : Axis) (s : ℝ) (x : Points n) :
    shiftTest t a s x = t (shift a (-s) x) := rfl

theorem shiftTest_swept (t : Test n) (a : Axis) (s : ℝ) :
    tsupport (shiftTest t a s) ⊆ shift a s '' tsupport t :=
  fun x hx => ⟨shift a (-s) x,shiftedSupport t a s hx,shift_inv a s x⟩

theorem physical_steps (N L : ℕ) :
    C.S.a N * (((C.S.denominator N).val * L : ℕ) : ℝ) = L := by
  unfold Schedule.a
  rw [Nat.cast_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (C.S.denominator N).property.ne.symm),one_mul]

private theorem shift_coord {s : ℝ} (b : Axis) (x : Points n) (i : Fin n) :
    shift a s x i b = x i b + s * (if b=a then 1 else 0) := by
  simp [shift_at,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

/-- Wrapping this cell translation gives the same real-cover coordinates
only under its strict target box hypothesis. -/
theorem translated_cells (k : ℤ) (r : Fin n → Site (C.side N p))
    (hf : shift a (C.S.a N*k) (Order.cells C N p r) ∈ Inside C.S p n) :
    Order.cells C N p (fun i => r i + offset a (k : Per (C.side N p))) =
      shift a (C.S.a N*k) (Order.cells C N p r) := by
  let d (i : Fin n) : Cover := lift (r i)+(k • (step a : Cover))
  have hr (i : Fin n) : lift (r i + offset a (k : Per (C.side N p))) = d i := by
    refine (lift_eq_iff).2 ⟨?_,?_⟩
    · ext b
      change r i b + (offset a (k : Per (C.side N p))) b = ((d i b : ℤ) : Per (C.side N p))
      by_cases hb : b = a
      · subst b; simp [d,step_apply,offset,lift]
      · simp [d,step_apply,offset,lift,hb]
    · intro b
      have hp := hf i b
      rw [shift_coord] at hp
      have hx : shift a (C.S.a N*k) (Order.cells C N p r) i b = C.S.a N * (d i b : ℝ) := by
        rw [shift_coord]
        change C.S.a N * (lift (r i) b : ℝ) + (C.S.a N * (k : ℝ)) * _ = _
        by_cases hb : b=a <;> simp [d,step_apply,hb] <;> push_cast <;> ring
      have hs := hf i b
      rw [hx,Schedule.radius,← C.S.span_side N p] at hs
      have ha := C.S.a_pos N
      have h₁ : C.S.a N * (-(C.side N p).val : ℝ) < C.S.a N * (2*(d i b : ℝ)) := by linarith [hs.1]
      have h₂ : C.S.a N * (2*(d i b : ℝ)) ≤ C.S.a N * ((C.side N p).val : ℝ) := by linarith [hs.2]
      exact ⟨by exact_mod_cast (mul_lt_mul_iff_right₀ ha).1 h₁,by exact_mod_cast (mul_le_mul_iff_right₀ ha).1 h₂⟩
  ext i b
  rw [shift_coord]
  change C.S.a N * (lift (r i + offset a (k : Per (C.side N p))) b : ℝ) =
    C.S.a N * (lift (r i) b : ℝ) + (C.S.a N * (k : ℝ)) * _
  rw [hr i]
  by_cases hb : b=a <;> simp [d,step_apply,hb] <;> push_cast <;> ring

def sitePush (a : Axis) (k : ℤ) (N p : ℕ) :
    (Fin n → Site (C.side N p)) ≃ (Fin n → Site (C.side N p)) :=
  Equiv.addRight (fun _ => offset a (k : Per (C.side N p)))

theorem exact_reindex (a : Axis) (k : ℤ) (t : Test n)
    (ht : suitable C.S p t) (hs : suitable C.S p (shiftTest t a (C.S.a N*k)))
    (r : Fin n → Site (C.side N p)) :
    shiftTest t a (C.S.a N*k) (Order.cells C N p (sitePush C a k N p r)) = t (Order.cells C N p r) := by
  let s := C.S.a N * (k:ℝ)
  let x := Order.cells C N p r
  let y := Order.cells C N p (sitePush C a k N p r)
  change t (shift a (-s) y) = t x
  by_cases h : t x = 0
  · rw [h]
    by_contra ht0
    have H := ht (subset_closure ht0)
    have hx := translated_cells (a := a) C (-k) (sitePush C a k N p r)
      (by change shift a (C.S.a N*((-k:ℤ):ℝ)) y ∈ _; simpa [s] using H)
    have hy : (fun i => (sitePush C a k N p r) i + offset a ((-k:ℤ) : Per (C.side N p))) = r := by
      funext i; simp [sitePush,offset]
    rw [hy] at hx
    apply ht0
    have ee : x = shift a (-s) y := by simpa [s,y] using hx
    rw [← ee,h]
  have H' := hs (subset_closure (show shiftTest t a s (shift a s x) ≠ 0 from by
    rw [shiftTest_apply,show shift a (-s) (shift a s x) = x by simpa only [neg_neg] using shift_inv a (-s) x]; exact h))
  have hy : y = shift a s x := translated_cells (a := a) C k r H'
  rw [hy,show shift a (-s) (shift a s x) = x by simpa only [neg_neg] using shift_inv a (-s) x]

end YM.Extraction.ComposedMark
#print axioms YM.Extraction.ComposedMark.translated_cells
#print axioms YM.Extraction.ComposedMark.exact_reindex
