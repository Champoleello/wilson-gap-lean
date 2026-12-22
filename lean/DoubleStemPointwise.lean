import YM.Extraction.Pairs


set_option autoImplicit false
noncomputable section
namespace YM.Extraction.Banks
open Function Set MeasureTheory Filter Lattice Wilson Cells Table.Pairing WithLp
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder
variable {G : Gauge} (C : Family G) {a : Axis} {N p : ℕ}

def doubledIntegrand (Q V : Table.PastTest C.book a) (N p : ℕ)
    (r : Fin (Q.n+V.n) → Site (C.side N p)) (U : Config G (C.side N p)) : ℂ :=
  ((C.S.a N : ℂ)^(4*(Q.n+V.n)) * withOther Q V (Order.cells C N p r)) *
    ∏ j, C.seen (tied Q.v V.v a j) (r j) U

theorem doubledIntegrand_reindexed (Q V : Table.PastTest C.book a)
    (H : C.Makes) (hq : C.sufficient N Q.v) (he : supported C Q p)
    (x : Fin Q.n → Site (C.side N p)) (y : Fin V.n → Site (C.side N p))
    (U : Config G (C.side N p)) :
    doubledIntegrand C Q V N p (Fin.append ((plane C N p a).reflect ∘ x) y) U =
      star (base C Q N p x ((plane C N p a).pullC G U)) * base C V N p y U := by
  unfold doubledIntegrand
  rw [tester C N p Q V x y he]
  simp only [base, Fin.prod_univ_add, Function.comp_apply, tied, Fin.append_left, Fin.append_right]
  have hh i := reflectedK C (x i) H (Q.v i) (K := plane C N p a) (hq i) U
  change ∀ i, C.seen (C.book.reflectedToken a (Q.v i)) _ U = _ at hh
  simp_rw [hh]
  simp only [star_prod, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
    Nat.mul_add, pow_add]
  ring

theorem doubledIntegrand_sum_pointwise (Q V : Table.PastTest C.book a)
    (H : C.Makes) (hq : C.sufficient N Q.v) (he : supported C Q p)
    (U : Config G (C.side N p)) :
    (∑ r, doubledIntegrand C Q V N p r U) =
      star (stem C Q N p ((plane C N p a).pullC G U)) * stem C V N p U := by
  classical
  obtain ⟨e,heq⟩ := backwards C Q V (plane C N p a)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ y, star (base C Q N p x ((plane C N p a).pullC G U)) * base C V N p y U := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [heq]; exact doubledIntegrand_reindexed C Q V H hq he x y U
    _ = _ := by
      simp only [stem, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

end YM.Extraction.Banks

#print axioms YM.Extraction.Banks.doubledIntegrand_reindexed
#print axioms YM.Extraction.Banks.doubledIntegrand_sum_pointwise
