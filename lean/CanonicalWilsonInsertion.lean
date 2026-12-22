import WilsonBridge
import PublicComplexSlab

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace YangMills
open YM.Lattice

variable {g : GaugeGroup} (C : YM.Family g.core)

def canonicalWilsonPolynomial (N p : ℕ) (t : C.book.Token) :
    MvPolynomial (YM.Source.Index g.core (C.localSection t.1).stencil) ℂ :=
  let v := (C.factory t.1 N p).terminal.symm t.2
  MvPolynomial.C (((C.path.S.a N : ℂ)^t.1)⁻¹) *
    (C.localSection t.1).evalC
      ((C.labels.level t.1).scaled (C.path.levels.clock.threshold N)⁻¹ v)

theorem canonicalWilsonInsertion (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Configuration g (C.side N p)) :
    (wilsonFamily C).insertion N p t o U =
      MvPolynomial.aeval (YM.Source.entry (expandAt o U))
        (canonicalWilsonPolynomial C N p t) := by
  change C.seen (N := N) (p := p) t o U = _
  simp [YM.Family.seen, YM.Family.O, YM.Source.TransferData.cylinder,
    YM.Source.initial, YM.Source.SectionData.places, YM.Source.SectionData.evaluate,
    canonicalWilsonPolynomial, smul_eq_mul]

theorem canonicalWilsonRibbonInsertion (N p : ℕ) (t : C.book.Token)
    (o : Site (C.side N p)) (U : Configuration g (C.side N p)) :
    let l := C.side N p
    let z : YM.Source.Index g.core (C.localSection t.1).stencil →
        PurityGap.RectSite l.val l.val × Fin 4 := fun j =>
      ((PurityGap.isotropicSiteEquiv l.val).symm (wrap l j.1.val.1 + o), j.1.val.2)
    let f : YM.Source.Index g.core (C.localSection t.1).stencil → g.image → ℂ :=
      fun j u => YM.Source.entry (fun _ => u) j
    (wilsonFamily C).insertion N p t o U =
      MvPolynomial.aeval (@PurityGap.cylinderRead _ g l g.core.probHaar (wilsonFamily C).probability (fun j => (z j).1.2)
        (fun j A _ H => f j (PurityGap.orientedRibbonLink (z j).1.1 (z j).2 A H)) U)
        (canonicalWilsonPolynomial C N p t) := by
  letI : MeasureTheory.IsProbabilityMeasure g.core.probHaar := (wilsonFamily C).probability
  dsimp only
  rw [canonicalWilsonInsertion]
  congr 2
  funext j
  have hh := @PurityGap.cylinderReadFromActualLinks _ g (C.side N p) g.core.probHaar (wilsonFamily C).probability U
    (fun j : YM.Source.Index g.core (C.localSection t.1).stencil =>
      ((PurityGap.isotropicSiteEquiv (C.side N p).val).symm
        (wrap (C.side N p) j.1.val.1 + o), j.1.val.2))
    (fun j u => YM.Source.entry (fun _ => u) j) j
  simp only [Equiv.apply_symm_apply] at hh
  exact hh.symm

#print axioms canonicalWilsonInsertion
#print axioms canonicalWilsonRibbonInsertion
end YangMills
