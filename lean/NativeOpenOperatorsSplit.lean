import NativeOpenGaussRaw
import NativeOpenNormalizedKernel
import NativeHS
import OperatorRescale

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Function PhysicalDiagonal MarkedGauge
open YM.Lattice YM.Slice.OpenConcat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
attribute [local instance] linkProb linkLeft linkRight
variable {g : GaugeGroup} {a : YM.Axis}

/-- Same normalization as Packet 4, with no change of the thermal sector or of β. -/
theorem normalized_open_stencil (C : YM.Family g.core) (N p : ℕ)
    (Q : YM.Table.PastTest C.book a) (makes : C.Makes)
    (B : YM.Slice.Brick a g.core (C.side N p))
    (hwidth : B.width < (C.side N p).val) (hreal : YM.Extraction.Banks.stem C Q N p = B.value 0)
    (hβ : 0 ≤ C.beta N p) (lam : ℝ)
    (k : Fin 3 → ℕ) (cap : ℕ) (h : ∀ j, k j ≤ cap) (c : Fin 3 → ℂ) :
    let R := normalizedClusterR C N p lam
    let X := normalizedClusterX C N p B lam
    normalizedClusterX C N p (stencil B k cap h c) lam =
      ∑ j, c j • (X.adjoint * R^(k j) * X * R^(cap-k j)) := by
  let n₀ := C.side N p
  let β := C.beta N p
  let T₀ := ExternalTransfer g n₀ β
  let A := slabG (g := g) B β
  have sup := slab_support (g := g) C N p Q makes B 0 hwidth hreal β
  have hclean := (supported_of_PRP (g := g) g.core.probHaar (cleanTransfer (L := n₀.val) g.core.probHaar β)
    (clean_PRP (g := g) (L := n₀.val) g.core.probHaar β hβ)).1
  have vp : ∀ x : gaugeSector (L := n₀.val) g.core.probHaar,
      cleanTransfer (L := n₀.val) g.core.probHaar β x ∈ gaugeSector (L := n₀.val) g.core.probHaar :=
    fun x => hclean x
  have hw : (stencil B k cap h c).width = B.width+B.width+cap := by
    change B.width+B.width+cap-1+1 = _
    have hp := B.width_pos
    omega
  let W := B.width+B.width+cap
  let P : ℂ := (((lam^W)⁻¹ : ℝ) : ℂ)
  let E (j : Fin 3) : GaussOp g n₀ := A.adjoint * T₀^(k j) * A * T₀^(cap-k j)
  have hS : slabG (g := g) (stencil B k cap h c) β = ∑ j, c j • E j :=
    slabG_stencil (g := g) B k cap h c β (fun x => sup.1 x) (fun x => sup.2 x) vp
  let p₀ : ℂ := ((lam⁻¹ : ℝ) : ℂ)
  let A₀ : GaussOp g n₀ := p₀^B.width • A
  let L : GaussOp g n₀ := p₀ • T₀
  let Af : GaussOp g n₀ := ((((lam^B.width)⁻¹ : ℝ) : ℂ) • A)
  have heA : A₀ = Af := congrArg (fun z : ℂ => z • A) (normalizing_factor lam B.width)
  have hep : p₀^W = P := normalizing_factor lam W
  have realP : star p₀ = p₀ := by simp [p₀]
  have hP : normalizedClusterX C N p (stencil B k cap h c) lam =
      P • slabG (g := g) (stencil B k cap h c) β :=
    congrArg (fun w : ℕ => (((lam^w)⁻¹ : ℝ) : ℂ) • slabG (g := g) (stencil B k cap h c) β) hw
  change normalizedClusterX C N p (stencil B k cap h c) lam =
    ∑ j, c j • (Af.adjoint * L^(k j) * Af * L^(cap-k j))
  calc
    _ = P • slabG (g := g) (stencil B k cap h c) β := hP
    _ = P • (∑ j, c j • E j) := congrArg (fun S : GaussOp g n₀ => P • S) hS
    _ = ∑ j, P • (c j • E j) := Finset.smul_sum (r := P)
    _ = _ := Finset.sum_congr rfl (fun j _ => calc
      _ = p₀^W • (c j • E j) := congrArg (fun z : ℂ => z • (c j • E j)) hep.symm
      _ = c j • (p₀^W • E j) := smul_comm (p₀^W) (c j) (E j)
      _ = c j • (A₀.adjoint * L^(k j) * A₀ * L^(cap-k j)) :=
        congrArg (fun Q₀ : GaussOp g n₀ => c j • Q₀)
          (YMThermalHS.SparseStencil.scaleWord A T₀ p₀ realP B.width (k j) cap (h j))
      _ = _ := congrArg (fun Q₀ : GaussOp g n₀ =>
          c j • (Q₀.adjoint * L^(k j) * Q₀ * L^(cap-k j))) heA)

#print axioms normalized_open_stencil
end YangMills.PurityGap.Packet4.OrderedWord
