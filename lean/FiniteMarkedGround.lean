import PrincipalGround
import ContractEndpoint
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

def finiteBasis : HilbertBasis I₀ ℂ V := (src).choose
def finiteGround : I₀ := (src).choose_spec.choose

local notation "b" => finiteBasis C N p hβ
local notation "o" => finiteGround C N p hβ

private theorem scaledEigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (x : E) (a t : ℝ) (hx : T x = (t:ℂ) • x) :
    (((a⁻¹:ℝ):ℂ) • T) x = ((t/a:ℝ):ℂ) • x := by
  change ((a⁻¹:ℝ):ℂ) • T x = _
  rw [hx,smul_smul,Complex.ofReal_div,Complex.ofReal_inv,div_eq_inv_mul]

theorem finiteSpectrum :
    (∀ i, b i = embedPhysical g.core.probHaar ((D).B i)) ∧ (o).1 = lam ∧
    (∀ i : I₀, R (b i) = ((i.1 / lam : ℝ):ℂ) • b i) ∧
    (∀ i : I₀, i.1 / lam ∈ Set.Icc (0:ℝ) 1) ∧
    (o).1 / lam = 1 ∧ Summable (fun i : I₀ => (i.1 / lam)^2) := by
  obtain ⟨hb,ho,he,hr,hs⟩ := (src).choose_spec.choose_spec
  refine ⟨hb,ho,?_,hr,?_,hs⟩
  · intro i
    exact scaledEigen (physicalTransferC g.core.probHaar (C.beta N p)) (b i) lam i.1 (he i)
  · change (o).1 / lam = 1
    change (o).1 = lam at ho
    rw [ho,div_self (physicalLambda_zero_pos g.core.probHaar (C.beta N p) hβ).ne']

theorem finiteMarked (A : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N A.v) (hs : supported C A p)
    (w : ℕ) (fits : stemFits C A N p 0 (w+1)) (hw : 2*(w+1)+2 ≤ M) :
    ∃ B : YM.Slice.Brick a g.core (C.side N p), B.width = w+1 ∧
      ClusterReadout C N p A B b lam ∧
      let z := (diagTrace b (R^M)).re
      let m := YM.Extraction.Order.smears C N p A.v A.f
      let G := (YM.Extraction.Order.smears C N p (tied A.v A.v a) (withOther A A)).re
      let c := ⟪b o,normalizedClusterX C N p B lam (b o)⟫_ℂ
      z = Z / lam^M ∧ ‖m-c‖^2 ≤ (z-1)*(G-‖m‖^2) := by
  have hp := physicalLambda_zero_pos (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ
  obtain ⟨B,hB,hR⟩ := existsClusterReadoutOfFit C N p A b lam hp makes hq hs w fits hw hβ
  obtain ⟨_,_,he,hr,ho,hq'⟩ := finiteSpectrum C N p hβ
  refine ⟨B,hB,hR,?_,nativeClusterProjection C N p A B b o lam hR _ he hr ho hq'⟩
  apply (eq_div_iff (pow_ne_zero _ hp.ne')).2
  exact (mul_comm _ _).trans hR.partition.symm

theorem delayedSameBasis (Q W : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k t : ℕ) (hf : stemFits C Q N p 0 (m+1))
    (hv : stemFits C W N p (k : Per (C.side N p)) (l+1))
    (hPeriod : (m+1)+k+(l+1)+(t+2)=M) :
    NativeClosureProposition C N p Q W makes hq hs m l k t hf hv hPeriod hβ b :=
  nativeCauchyInput C N p Q W makes hq hs m l k t hf hv hPeriod hβ b

#print axioms finiteSpectrum
#print axioms finiteMarked
#print axioms delayedSameBasis
end YangMills.PurityGap.Packet4.TopBridge
