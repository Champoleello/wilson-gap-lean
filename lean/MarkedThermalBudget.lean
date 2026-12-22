import FiniteMarkedGround
import ColumnVariance
import ThermalReplay
noncomputable section
namespace YangMills.PurityGap.Packet4.TopBridge
open MeasureTheory Function PhysicalDiagonal OrderedWord MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] OrderedWord.linkProb OrderedWord.linkLeft OrderedWord.linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {g : GaugeGroup} {a : YM.Axis}
variable (C : YM.Family g.core) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
set_option quotPrecheck false
local notation "V" => gaugeSector (L := (C.side N p).val) g.core.probHaar
local notation "D" => wilsonPhysicalData (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ
local notation "I₀" => (Σ t, (D).J t)
local notation "lam" => physicalLambda (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ 0
local notation "M" => (C.side N p).val
local notation "R" => normalizedClusterR C N p lam
local notation "Z" => rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar
local notation "src" => groundBasis (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ

local notation "b" => finiteBasis C N p hβ
local notation "o" => finiteGround C N p hβ

theorem physicalThermal (s t : ℕ) (hside : aLength s = C.side N p)
    (hMc : McircleAt (wilsonFamily C) N p (t+2))
    (hlo : 2*(aLength t).val ≤ M) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hcut : ((aLength t).val : ℝ) ≤ ((C.S.denominator N).val : ℝ)*t₀) :
    Z / lam^M - 1 ≤ Real.exp (-(Real.log (63/32 : ℝ) / t₀) * ((C.S.period p).val:ℝ)) / 4096 := by
  let W := wilsonFamily C
  have he : (aLength s).val = (C.side N p).val := congrArg Subtype.val hside
  have hh := ThermalReplay.native_thermal_budget W N p t s hβ hMc (by simpa only [he] using hlo) he t₀ ht₀ hcut
  let F (d : YM.Lattice.Side) := rectangularWilsonPartition g d.val d.val (C.beta N p) g.core.probHaar /
    (physicalLambda (L := d.val) g.core.probHaar (C.beta N p) hβ 0)^d.val - 1
  change F (C.side N p) ≤ _
  rw [← hside]
  change rectangularWilsonPartition g (aLength s).val (aLength s).val (C.beta N p) g.core.probHaar /
    (an_physicalLambda (L := aCube s) g.core.probHaar (C.beta N p) hβ 0)^(aLength s).val - 1 ≤ _ at hh
  have hw : W.period p = C.S.period p := rfl
  rw [cubeGroundEq,hw] at hh
  exact hh

private theorem passVariance {z : ℝ} {m G n d : ℂ}
    (hm : m = n / (z:ℂ)) (hg : G = d / (z:ℂ)) (hv : ‖n / (z:ℂ)‖^2 ≤ d.re/z) :
    0 ≤ G.re-‖m‖^2 := by rw [hm,hg,Complex.div_ofReal_re]; exact sub_nonneg.mpr hv

theorem markedThermalBudget (A : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (w : ℕ) (fits : stemFits C A N p 0 (w+1)) (hw : 2*(w+1)+2 ≤ M)
    (t : ℕ) (hMc : McircleAt (wilsonFamily C) N p (t+2))
    (hlo : 2*(aLength t).val ≤ M) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hcut : ((aLength t).val : ℝ) ≤ ((C.S.denominator N).val : ℝ)*t₀) :
    ∃ B : YM.Slice.Brick a g.core (C.side N p), B.width = w+1 ∧ ClusterReadout C N p A B b lam ∧
      let z := (diagTrace b (R^M)).re
      let m := YM.Extraction.Order.smears C N p A.v A.f
      let G := (YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A)).re
      let c := ⟪b o,normalizedClusterX C N p B lam (b o)⟫_ℂ
      let E := Real.exp (-(Real.log (63/32 : ℝ)/t₀) * ((C.S.period p).val:ℝ)) / 4096
      z = Z / lam^M ∧ z-1 ≤ E ∧ 0 ≤ G-‖m‖^2 ∧
        ‖m-c‖^2 ≤ (z-1)*(G-‖m‖^2) ∧ ‖m-c‖^2 ≤ E*(G-‖m‖^2) := by
  obtain ⟨B,hB,hR,hZ,hproj⟩ := finiteMarked C N p hβ A makes hq hs w fits hw
  obtain ⟨_,_,he,hr,_,hss⟩ := finiteSpectrum C N p hβ
  let s := M-2
  have hside : aLength s = C.side N p := by
    apply Subtype.ext; change s+2=M; dsimp only [s]; omega
  have ht := physicalThermal C N p hβ s t hside hMc hlo t₀ ht₀ hcut
  rw [← hZ] at ht
  have hvar : 0 ≤ (YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A)).re -
      ‖YM.Extraction.Order.smears C N p A.v A.f‖^2 := by
    exact passVariance hR.mean hR.gram (operatorVariance b R (normalizedClusterX C N p B lam) _ he hr hss M B.width hR.fit)
  exact ⟨B,hB,hR,hZ,ht,hvar,hproj,hproj.trans (mul_le_mul_of_nonneg_right ht hvar)⟩

#print axioms physicalThermal
#print axioms markedThermalBudget
end YangMills.PurityGap.Packet4.TopBridge
