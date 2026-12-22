import CoverNamedReadout
import FiniteMarkedGround

noncomputable section
namespace YangMills.PurityGap.Packet5.CoverCutover
open YM YM.Lattice YM.Extraction.Banks YM.Extraction.ComposedMark YM.Extraction.PeriodicCut
open YM.Extraction.MovingTest
open YangMills.PurityGap.Packet4.OrderedWord YangMills.PurityGap.Packet4.TopBridge
open YangMills.PurityGap.Packet4.PhysicalDiagonal YangMills.PurityGap.Packet4.MarkedGauge YMThermalHS MeasureTheory Set Filter
open scoped Matrix.Norms.Frobenius BigOperators Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option Elab.async false
attribute [local instance] YangMills.PurityGap.Packet4.OrderedWord.linkProb
  YangMills.PurityGap.Packet4.OrderedWord.linkLeft YangMills.PurityGap.Packet4.OrderedWord.linkRight
variable {g : GaugeGroup} {a : Axis} (C : Family g.core)

def PrincipalIntake (Q : Table.PastTest C.book a) (N p L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) : Prop :=
  let A := K Q L d n q hL
  let M := (C.side N p).val
  ∃ (B : Slice.Brick a g.core (C.side N p)) (hβ : 0 ≤ C.beta N p),
    let W := actualBrick C N p d n q B
    YM.Extraction.CoverCutover.Row C Q N p L d n q hL B ∧
    ClusterReadout C N p A W (finiteBasis C N p hβ)
      (physicalLambda (L := M) g.core.probHaar (C.beta N p) hβ 0) ∧
    YM.Extraction.Order.smears C N p A.v A.f =
      ∑ j : Fin 3, coefficients q j * pairedRead C N p Q (delayed Q (delays d n j))

/-- The strongest geometric/marked-readout intake used below: all fields
use the same C, N, p, Haar-probability normalization, base brick and actual
chronological stencil. A possible McircleAt and the Gauss operator identity
stay separate, as do the UV/volume limits. -/
theorem late_principal_intake (f : YM.Extraction.Order)
    (Q : Table.PastTest C.book a) (L d n : ℕ) (q : ℝ) (hLp : 0 < L)
    (hL : strictCap Q L) (H : C.Makes) :
    f.late fun N p => PrincipalIntake C Q N p L d n q hL := by
  have E := YM.Extraction.CoverCutover.cover_stages_late C f Q L d n q hLp hL H
  unfold YM.Extraction.Order.late at E ⊢
  filter_upwards [E] with k Eₖ
  filter_upwards [Eₖ] with j Hj
  obtain ⟨B,hr⟩ := Hj
  let N := f.mesh j
  let p := f.per k
  have hβ : 0 ≤ C.beta N p := by
    obtain ⟨_,_,_,_,_,_,_,_,hp⟩ := hr
    exact hp
  let b := finiteBasis C N p hβ
  let lam := physicalLambda (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ 0
  have hp : 0 < lam :=
    physicalLambda_zero_pos (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ
  obtain ⟨_,hread,hmean⟩ := named_readout C N p Q L d n q hL H B hr b lam hp
  exact ⟨B,hβ,hr,hread,hmean⟩

/-- Same exact marked-test construction for all fixed sparse indices, with
the positive integer cap chosen once for Q. This does not claim uniform
discrete thresholds in n; the eventuality is inside the n quantifier. -/
theorem exists_cap_principal_intake (f : YM.Extraction.Order)
    (Q : Table.PastTest C.book a) (H : C.Makes) :
    ∃ (L : ℕ) (hL : strictCap Q L), 0 < L ∧ ∀ (d n : ℕ) (q : ℝ),
      f.late fun N p => PrincipalIntake C Q N p L d n q hL := by
  obtain ⟨L,hLp,hL⟩ := YM.Extraction.CoverCutover.exists_integer_cap C Q
  exact ⟨L,hL,hLp,fun d n q => late_principal_intake C f Q L d n q hLp hL H⟩

end YangMills.PurityGap.Packet5.CoverCutover
#print axioms YangMills.PurityGap.Packet5.CoverCutover.late_principal_intake
#print axioms YangMills.PurityGap.Packet5.CoverCutover.exists_cap_principal_intake
