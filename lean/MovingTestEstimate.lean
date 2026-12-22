import YM.Extraction.Held

noncomputable section
namespace YM.Extraction.MovingTest
open Set Filter Lattice
open scoped Topology BigOperators
set_option autoImplicit false
variable {G : Gauge} (C : Family G) {n : ℕ}

/-- The positions are unchanged: only test weights move. The native bound is
needed on the support of the difference, not at every tuple on the torus. -/
theorem smear_sub_le (N p : ℕ) (v : Fin n → C.book.Token) (t w : Test n)
    (D ε : ℝ) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (h : ∀ r : Fin n → Site (C.side N p), t (Order.cells C N p r) ≠ w (Order.cells C N p r) →
      ‖C.numeric N p v r‖ ≤ D)
    (hz : ∀ x, ‖t x-w x‖ ≤ ε) :
    ‖Order.smears C N p v t-Order.smears C N p v w‖ ≤
      ((C.S.period p).val:ℝ)^(4*n) * (ε*D) := by
  classical
  unfold Order.smears
  rw [← mul_sub,← Finset.sum_sub_distrib,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (C.S.a_pos N).le]
  simp_rw [← sub_mul]
  have hw : ‖∑ r : Fin n → Site (C.side N p),
      (t (Order.cells C N p r)-w (Order.cells C N p r))*C.numeric N p v r‖ ≤
      ∑ _r : Fin n → Site (C.side N p), ε*D := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    by_cases hr : t (Order.cells C N p r) = w (Order.cells C N p r)
    · rw [hr,sub_self,zero_mul,norm_zero]; exact mul_nonneg he hD
    rw [norm_mul]
    exact mul_le_mul (hz _) (h r hr) (norm_nonneg _) he
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg (C.S.a_pos N).le _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_pi_const,
    site_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,← pow_mul,
    ← mul_assoc,← mul_pow,C.S.span_side N p]

lemma on_cells (N p : ℕ) (v : Fin n → C.book.Token) (r : Fin n → Site (C.side N p)) :
    lifted C N p v (fun i => lift (r i)) = C.numeric N p v r := by
  unfold lifted
  congr 1
  funext i
  exact wrap_lift (r i)

/-- Quantitative comparison at each fixed p. It uses NoHit, not Cyclic,
so equality of a spatial projection of separated points is permitted. -/
theorem row_error (f : Order) (p : ℕ) (B : Bound C f) (v : Fin n → C.book.Token)
    {K : Set (Points n)} (hK : IsCompact K) (hki : K ⊆ Inside C.S p n) (hkc : K ⊆ conf n)
    (t : Test n) (w : ℕ → Test n) (ε : ℕ → ℝ)
    (he : ∀ j, 0 ≤ ε j) (hz : ∀ j x, ‖w j x-t x‖ ≤ ε j)
    (hhelp : ∀ᶠ j : ℕ in atTop, ∀ x, w j x ≠ t x → x ∈ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j : ℕ in atTop,
      ‖Order.smears C (f.mesh j) p v (w j)-Order.smears C (f.mesh j) p v t‖ ≤
        ((C.S.period p).val:ℝ)^(4*n) * (ε j*D) := by
  obtain ⟨D,hD,H⟩ := B.cyclic n v p K hK
    (fun x hx => (no_wrap_hit C.S (hki hx)).2 (hkc hx))
  refine ⟨D,hD,?_⟩
  filter_upwards [H,hhelp] with j hj hm
  refine smear_sub_le C _ _ v _ _ D (ε j) hD (he j) (fun r hr => ?_) (hz j)
  rw [← on_cells C (f.mesh j) p v r]
  apply hj
  exact hm _ hr

/-- Replace a fixed-test row read by the moving tests only after using an
independent quantitative majorant at the same row. -/
theorem row_read (f : Order) (p : ℕ) (B : Bound C f) (v : Fin n → C.book.Token)
    {K : Set (Points n)} (hK : IsCompact K) (hki : K ⊆ Inside C.S p n) (hkc : K ⊆ conf n)
    (t : Test n) (w : ℕ → Test n) (ε : ℕ → ℝ)
    (he : ∀ j, 0 ≤ ε j) (hz : ∀ j x, ‖w j x-t x‖ ≤ ε j)
    (hhelp : ∀ᶠ j : ℕ in atTop, ∀ x, w j x ≠ t x → x ∈ K)
    (hε : Tendsto ε atTop (𝓝 0)) {L : ℂ}
    (ht : Tendsto (fun j => Order.smears C (f.mesh j) p v t) atTop (𝓝 L)) :
    Tendsto (fun j => Order.smears C (f.mesh j) p v (w j)) atTop (𝓝 L) := by
  obtain ⟨D,hD,H⟩ := row_error C f p B v hK hki hkc t w ε he hz hhelp
  have hh : Tendsto (fun j => Order.smears C (f.mesh j) p v (w j) -
    Order.smears C (f.mesh j) p v t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) H
    simpa only [zero_mul,mul_zero] using
      (hε.mul_const D).const_mul (((C.S.period p).val:ℝ)^(4*n))
  simpa only [sub_add_cancel,zero_add] using hh.add ht

/-- The native producer can be used without choosing another family or
extraction. Wcmain is intentionally not inferred from Ordered. -/
theorem bound_of_witness (f : Order) (H : C.Makes) (W : Wcmain C) : Bound C f :=
  Around.size_done H ((Wcmain.projects C f H W).book C f)

end YM.Extraction.MovingTest
#print axioms YM.Extraction.MovingTest.smear_sub_le
#print axioms YM.Extraction.MovingTest.row_error
#print axioms YM.Extraction.MovingTest.row_read
#print axioms YM.Extraction.MovingTest.bound_of_witness
