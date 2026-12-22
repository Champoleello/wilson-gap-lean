import AssembleCluster
import PurityGapWilsonActualCubeEndpoint
noncomputable section
namespace YangMills.PurityGap.Packet4.TopBridge
open MeasureTheory Function PhysicalDiagonal OrderedWord MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] OrderedWord.linkProb OrderedWord.linkLeft OrderedWord.linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (h : Measure g.image) [IsProbabilityMeasure h] [h.IsMulLeftInvariant] [h.IsMulRightInvariant]
local notation "V" => gaugeSector (L := L) h
local notation "U" => wilsonGaussSubspace (L := L) h

theorem embedInner (x y : U) :
    ⟪embedPhysical h x, embedPhysical h y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  change ⟪embedR h x.val, embedR h y.val⟫_ℂ = (⟪x.val,y.val⟫_ℝ : ℂ)
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp x.val,Complex.ofRealCLM.coeFn_compLp y.val] with z hx hy
  change ⟪(Complex.ofRealCLM.compLp x.val) z,(Complex.ofRealCLM.compLp y.val) z⟫_ℂ = _
  rw [hx,hy]
  simp [RCLike.inner_apply]

theorem embedSmul (x : U) (t : ℝ) :
    embedPhysical h (t • x) = (t:ℂ) • embedPhysical h x := by
  apply Subtype.ext
  change Complex.ofRealCLM.compLp (t • x.val) = (t:ℂ) • Complex.ofRealCLM.compLp x.val
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (t • x.val), Lp.coeFn_smul t x.val,
    Lp.coeFn_smul (t:ℂ) (Complex.ofRealCLM.compLp x.val), Complex.ofRealCLM.coeFn_compLp x.val] with z ha hb hc hd
  rw [ha,hc]
  change (( (t • x.val) z : ℝ) : ℂ) = (t:ℂ) * (Complex.ofRealCLM.compLp x.val) z
  rw [hb,hd]
  simp

theorem complexBasis {ι : Type*} (d : HilbertBasis ι ℝ U) :
    ∃ b : HilbertBasis ι ℂ V, ∀ i, b i = embedPhysical h (d i) := by
  classical
  let v : ι → V := fun i => embedPhysical h (d i)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show ⟪v i,v j⟫_ℂ = ((⟪d i,d j⟫_ℝ):ℂ) from embedInner h _ _, orthonormal_iff_ite.mp d.orthonormal i j]
    split <;> simp
  have hb : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨r,s,hrs⟩ := physical_re_im h x
    have hz (i : ι) : ⟪v i,x⟫_ℂ = 0 := hx (v i) (Submodule.subset_span (Set.mem_range_self i))
    have hj (i : ι) : ⟪d i,r⟫_ℝ = 0 ∧ ⟪d i,s⟫_ℝ = 0 := by
      have hh := hz i
      rw [hrs,inner_add_right,inner_smul_right] at hh
      change ⟪embedPhysical h (d i),embedPhysical h r⟫_ℂ + Complex.I * ⟪embedPhysical h (d i),embedPhysical h s⟫_ℂ = 0 at hh
      rw [embedInner,embedInner] at hh
      exact ⟨by simpa using congrArg Complex.re hh,by simpa using congrArg Complex.im hh⟩
    have hzero (y : U) (hy : ∀ i, ⟪d i,y⟫_ℝ = 0) : y = 0 := by
      apply d.repr.injective
      apply lp.ext; funext i
      rw [d.repr_apply_apply,hy,map_zero]; rfl
    rw [hzero r (fun i => (hj i).1),hzero s (fun i => (hj i).2)] at hrs
    have he : embedPhysical h (0:U) = 0 := by
      apply Subtype.ext; change Complex.ofRealCLM.compLp 0 = 0
      exact map_zero (Complex.ofRealCLM.compLpₗ 2 (wilsonSpatialHaar (L := L) h))
    simpa [he] using hrs
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot ho hb,fun i => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot ho hb) i⟩

#print axioms complexBasis
end YangMills.PurityGap.Packet4.TopBridge
