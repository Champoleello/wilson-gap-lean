import CanonicalWilsonInsertion

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace YangMills
open YM.Lattice PurityGap
set_option maxHeartbeats 6000000

variable {g : GaugeGroup} (C : YM.Family g.core)
abbrev MarkIndex {n : ℕ} (ts : Fin n → C.book.Token) :=
  Σ i : Fin n, YM.Source.Index g.core (C.localSection (ts i).1).stencil

def canonicalCyclePolynomial (N p : ℕ) {n : ℕ} (ts : Fin n → C.book.Token) :
    MvPolynomial (MarkIndex C ts) ℂ :=
  ∏ i, MvPolynomial.rename (Sigma.mk i) (canonicalWilsonPolynomial C N p (ts i))

def canonicalMarkLink (N p : ℕ) {n : ℕ} (ts : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) (j : MarkIndex C ts) :
    RectSite (C.side N p).val (C.side N p).val × Fin 4 :=
  ((isotropicSiteEquiv _).symm (wrap (C.side N p) j.2.1.val.1 + x j.1), j.2.1.val.2)

def canonicalMarkRead (N p : ℕ) {n : ℕ} (ts : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) (j : MarkIndex C ts)
    (A _ : SpatialConfiguration g (C.side N p).val) (H : RibbonConfiguration g (C.side N p).val) : ℂ :=
  YM.Source.entry (fun _ => orientedRibbonLink (canonicalMarkLink C N p ts x j).1.1
    (canonicalMarkLink C N p ts x j).2 A H) j.2

theorem canonicalWilsonCycleProduct (N p : ℕ) {n : ℕ} (ts : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) (U : Configuration g (C.side N p)) :
    (∏ i, (wilsonFamily C).insertion N p (ts i) (x i) U) =
      (canonicalCyclePolynomial C N p ts).eval
        (@cylinderRead _ g _ g.core.probHaar (wilsonFamily C).probability
          (fun j => (canonicalMarkLink C N p ts x j).1.2) (canonicalMarkRead C N p ts x) U) := by
  unfold canonicalCyclePolynomial
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [MvPolynomial.eval_rename]
  exact canonicalWilsonRibbonInsertion C N p (ts i) (x i) U

theorem canonicalWilsonMomentCycle (N p : ℕ) {n : ℕ} (ts : Fin n → C.book.Token)
    (x : Fin n → Site (C.side N p)) :
    let l := C.side N p
    let haar := g.core.probHaar
    let β := C.beta N p
    let P := canonicalCyclePolynomial C N p ts
    let R := ribbonMonomial (fun j => (canonicalMarkLink C N p ts x j).1.2)
      (canonicalMarkRead C N p ts x)
    let Z := rectangularWilsonPartition g l.val l.val β haar
    0 < Z →
    Measurable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) →
    (∀ m ∈ P.support, Integrable (complexMarkedRibbonProduct β (R m))
      ((Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar).prod
        (Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val => haar))) →
    (wilsonFamily C).finiteMoment N p ts x =
      Z⁻¹ • (∑ m ∈ P.support, P.coeff m *
        ∫ U : SpatialSlices g.image l.val l.val,
          (∏ t : ZMod l.val, complexMarkedKernel β haar (R m t) (U t) (U (t+1)))
          ∂(Measure.pi fun _ : ZMod l.val => Measure.pi fun _ : Spatial l.val × Fin 3 => haar)) := by
  dsimp only
  intro hZ hw hi
  unfold WilsonFamily.finiteMoment
  simp_rw [canonicalWilsonCycleProduct C N p ts x]
  exact @publicWilsonPolynomialMoment _ g _ _ g.core.probHaar (wilsonFamily C).probability
    _ _ _ hZ hw hi

theorem canonicalWilsonPairReality (N p : ℕ) (h : C.Makes) (t u : C.book.Token)
    (ht : C.ref t.1 ≤ N) (o q : Site (C.side N p))
    (U : Configuration g (C.side N p)) :
    (wilsonFamily C).insertion N p ⟨t.1, star t.2⟩ o U *
      (wilsonFamily C).insertion N p u q U =
      star (C.O N p t.2 o U) * C.O N p u.2 q U := by
  change C.O N p (star t.2) o U * C.O N p u.2 q U = _
  rw [C.reality h ht]

#print axioms canonicalWilsonPairReality
#print axioms canonicalWilsonCycleProduct
#print axioms canonicalWilsonMomentCycle
end YangMills
