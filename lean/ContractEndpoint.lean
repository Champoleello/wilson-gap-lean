import ContractCable
import MinimalClosureStatement
noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
set_option trace.Elab.command true
set_option backward.isDefEq.respectTransparency false

open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped Matrix.Norms.Frobenius
attribute [local instance] linkProb linkLeft linkRight

theorem nativeCauchyInput {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (Q W : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k t : ℕ)
    (hf : stemFits C Q N p 0 (m+1))
    (hv : stemFits C W N p (k : Per (C.side N p)) (l+1))
    (hPeriod : (m+1)+k+(l+1)+(t+2)=(C.side N p).val)
    (hβ : 0 ≤ C.beta N p)
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar)) :
    NativeClosureProposition (g := g) (a := a) (ι := ι) C N p Q W makes hq hs m l k t hf hv hPeriod hβ b := by
  have hcycle := nativeDoubledSmearCycle (G := g.core) (a := a) (N := N) (p := p) C
    Q W makes hq hs m l k (t+2) hf hv hPeriod
  obtain ⟨F,H,hwf,hwh,hQ,hW,hcycleFH⟩ := hcycle
  have hF : F.width < (C.side N p).val := by omega
  have hH : H.width < (C.side N p).val := by omega
  have hU := compressedExternal (g := g) (a := a) C N p Q W makes F H k t hF hH hQ hW (C.beta N p) hβ
  let s : ℂ := YM.Extraction.Order.smears C N p (tied Q.v W.v a) (withOther Q W)
  have hsTrace := externalNormalized (g := g) (a := a) (n := C.side N p) (ι := ι)
    F H (C.beta N p) hβ k t b hU s hcycleFH
  -- Unfold the specification at the single construction site, not at every binder.
  unfold NativeClosureProposition
  exact ⟨torusZ_pos g (C.side N p) (C.beta N p),F,H,hwf,hwh,hQ,hW,hsTrace⟩
#print axioms nativeCauchyInput

end YangMills.PurityGap.Packet4.OrderedWord
