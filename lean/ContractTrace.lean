import ContractCompression
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open YM.Lattice YM.Extraction.Banks
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linkProb linkLeft linkRight

-- A generic Hilbert-space transport. Never unfolds gauge-sector topology while rewriting.
theorem transportCutData {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (A B U : E →L[ℂ] E) (hU : A*B = U) (c : ℂ)
    (hS : Summable (fun i => ‖⟪b i,A (B (b i))⟫_ℂ‖))
    (hD : c = ∑' i, ⟪b i,A (B (b i))⟫_ℂ) :
    Summable (fun i => ‖⟪b i,U (b i)⟫_ℂ‖) ∧ c = ∑' i, ⟪b i,U (b i)⟫_ℂ := by
  have he := transportDiagonal b A B U hU
  exact ⟨(congrArg (fun f : ι → ℂ => Summable (fun i => ‖f i‖)) he).mp hS,
    hD.trans (congrArg (fun f : ι → ℂ => ∑' i, f i) he)⟩

def CableCycle (g : GaugeGroup) {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) : ℂ :=
  YM.TimeKernel.closed (YM.Slice.trans n g.core a) (nativeWord F H β k (t+2))

-- Outside the family context: n, beta and both witnesses are now rigid.
set_option diagnostics true in
theorem rawBeforeCompression {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β) (k t : ℕ)
    (b : HilbertBasis ι ℂ (gaugeSector (L := n.val) g.core.probHaar)) :
    let A := ExternalRow g F H β k t
    let B := (ExternalTransfer g n β)^2
    Summable (fun i => ‖⟪b i,A (B (b i))⟫_ℂ‖) ∧
      CableCycle g F H β k t = ∑' i, ⟪b i,A (B (b i))⟫_ℂ := by
  let V := gaugeSector (L := n.val) g.core.probHaar
  let P := prefixR F H β k t
  let R := rightKernel (g := g) (a := a) (n := n) F H β k t
  have hp : 0 < ([] ++ P).length := Nat.zero_lt_succ _
  have hw := nativeRight_word (g := g) (a := a) (n := n) F H β k t
  have hc (j : LeafK g a n) (hj : j ∈ P++[YM.Slice.heat a β,YM.Slice.heat a β]++[]) :
      Continuous (transportedLeaf g a n j) :=
    nativeMemberContinuous (g := g) (a := a) (n := n) F H β k (t+2) j
      ((congrArg (fun w : List (LeafK g a n) => j ∈ w) hw).mpr hj)
  let ext := adapted V b
  let s := Classical.choose ext
  let exBasis := Classical.choose_spec ext
  let e := Classical.choose exBasis
  let exEmbedding := Classical.choose_spec exBasis
  let f := Classical.choose exEmbedding
  have hbe := (Classical.choose_spec exEmbedding).1
  have horth := (Classical.choose_spec exEmbedding).2
  have ht := splitTrace (g := g) (a := a) (n := n) β hβ P [] hp hc e
  have hd := cut_diagonal_physical (g := g) (L := n.val)
    g.core.probHaar β hβ b e f hbe horth R
    (split_cont (g := g) (a := a) (n := n) β P [] hp hc)
  have hcycle := (congrArg (YM.TimeKernel.closed (YM.Slice.trans n g.core a)) hw).trans ht
  exact ⟨hd.1,hcycle.trans hd.2⟩
#print axioms rawBeforeCompression

theorem externalRawTrace {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β) (k t : ℕ)
    (b : HilbertBasis ι ℂ (gaugeSector (L := n.val) g.core.probHaar))
    (hU : ExternalRow g F H β k t * (ExternalTransfer g n β)^2 = ExternalWord g F H β k t) :
    let U := ExternalWord g F H β k t
    Summable (fun i => ‖⟪b i,U (b i)⟫_ℂ‖) ∧
      CableCycle g F H β k t = ∑' i, ⟪b i,U (b i)⟫_ℂ := by
  have hr := rawBeforeCompression (g := g) (a := a) (n := n) (ι := ι) F H β hβ k t b
  exact transportCutData (E := ↥(gaugeSector (L := n.val) g.core.probHaar)) (ι := ι)
    b (ExternalRow g F H β k t) ((ExternalTransfer g n β)^2)
    (ExternalWord g F H β k t) hU (CableCycle g F H β k t) hr.1 hr.2

#print axioms externalRawTrace
end YangMills.PurityGap.Packet4.OrderedWord
