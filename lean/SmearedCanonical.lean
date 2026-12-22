import NativeStemCycle
import CanonicalCutTrace

/- Candidate source, not elaborated. Terms of zero test weight require no clean-cut assumption. -/
noncomputable section
namespace YangMills.PurityGap.Packet4
open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} (F : YM.Family g.core) (N p : ℕ) {n : ℕ}

def cutNumerator {ι : Type*}
    (ts : Fin n → F.book.Token) (x : Fin n → Site (F.side N p))
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := (F.side N p).val) g.core.probHaar)))
    (c : ZMod (F.side N p).val) (hM : 3 ≤ (F.side N p).val) : ℂ :=
  let l := F.side N p
  let β := F.beta N p
  let P := canonicalCyclePolynomial F N p ts
  let μ := wilsonSpatialHaar (L := l.val) g.core.probHaar
  let loc := fun j => (canonicalMarkLink F N p ts x j).1.2
  let read := canonicalMarkRead F N p ts x
  let J := fun z : WilsonSlice g l.val × WilsonSlice g l.val => (publicWilsonKernel β g.core.probHaar z.1 z.2 : ℂ)
  let K := fun m t => complexMarkedKernel β g.core.probHaar (ribbonMonomial loc read m t)
  ∑ m ∈ P.support, P.coeff m *
    markedDiagonal μ e (cutRowOperator μ (restRibbonKernel μ (K m) c hM (fun _ => 1)))
      (cutRowOperator μ (markedConvolution μ J J))

theorem smearAsCutNumerators {ι : Type*}
    (ts : Fin n → F.book.Token) (t : YM.Test n)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := (F.side N p).val) g.core.probHaar)))
    (c : (Fin n → Site (F.side N p)) → ZMod (F.side N p).val)
    (hM : 3 ≤ (F.side N p).val) (hβ : 0 ≤ F.beta N p)
    (hcut : ∀ x, t (YM.Extraction.Order.cells F N p x) ≠ 0 →
      ∀ m ∈ (canonicalCyclePolynomial F N p ts).support, ∀ j ∈ m.support,
        (canonicalMarkLink F N p ts x j).1.2 ≠ c x ∧
        (canonicalMarkLink F N p ts x j).1.2 ≠ c x + 1) :
    YM.Extraction.Order.smears F N p ts t =
      (F.S.a N : ℂ)^(4*n) * ∑ x : Fin n → Site (F.side N p),
        t (YM.Extraction.Order.cells F N p x) *
        ((rectangularWilsonPartition g (F.side N p).val (F.side N p).val
          (F.beta N p) g.core.probHaar)⁻¹ • cutNumerator F N p ts x e (c x) hM) := by
  classical
  unfold YM.Extraction.Order.smears
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : t (YM.Extraction.Order.cells F N p x) = 0
  · simp [hx]
  congr 1
  rw [← moment_eq F N p ts x]
  exact (canonicalMomentCutTrace F N p ts x e (c x) hM hβ) (hcut x hx)

end YangMills.PurityGap.Packet4
