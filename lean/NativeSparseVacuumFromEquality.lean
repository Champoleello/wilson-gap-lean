import NativeOpenStencil
import SpectralThermalBand
import MarkedThermalBudget

noncomputable section
namespace YangMills.PurityGap.Packet4.TopBridge
open MeasureTheory Function PhysicalDiagonal OrderedWord MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Slice.OpenConcat
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] OrderedWord.linkProb OrderedWord.linkLeft OrderedWord.linkRight
variable {g : GaugeGroup} {a : YM.Axis}

def sparseDelay (s n : ℕ) (j : Fin 3) : ℕ := (n+j.val)*s
theorem sparseDelay_le (s n : ℕ) (j : Fin 3) : sparseDelay s n j ≤ (n+2)*s := by
  apply Nat.mul_le_mul_right
  have hj := j.isLt
  omega

variable (C : YM.Family g.core) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
set_option quotPrecheck false
local notation "l₀" => physicalLambda (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ 0
local notation "R" => normalizedClusterR C N p l₀
local notation "b" => finiteBasis C N p hβ
local notation "o" => finiteGround C N p hβ
local notation "M" => (C.side N p).val
local notation "D" => (C.S.denominator N).val
local notation "V₀" => (C.S.period p).val

/-- If the native unmarked thermal budget holds on this regulator, the actual
same-basis vacuum element of the normalized, padded stencil has nonnegative real part.
No marked cluster readout is asserted here. -/
theorem finiteSparseVacuumOfTrace (B : YM.Slice.Brick a g.core (C.side N p))
    (hM : 2 ≤ M) (d n : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (htrace : (diagTrace b (R^M)).re-1 ≤ Real.exp (-Δ*(V₀:ℝ))/4096)
    (hmark :
      let q := Real.exp (-Δ*(d:ℝ))
      let s := d*D
      let X := normalizedClusterX C N p B l₀
      let K := stencil B (sparseDelay s n) ((n+2)*s) (sparseDelay_le s n)
        (fun j => (SparseStencil.weights q j : ℂ))
      normalizedClusterX C N p K l₀ =
        ∑ j : Fin 3, (SparseStencil.weights q j : ℂ) •
          (X.adjoint * R^(sparseDelay s n j) * X * R^((n+2)*s-sparseDelay s n j))) :
    let q := Real.exp (-Δ*(d:ℝ))
    let s := d*D
    let K := stencil B (sparseDelay s n) ((n+2)*s) (sparseDelay_le s n)
      (fun j => (SparseStencil.weights q j : ℂ))
    0 ≤ (⟪b o, normalizedClusterX C N p K l₀ (b o)⟫_ℂ).re := by
  let q := Real.exp (-Δ*(d:ℝ))
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) (by positivity))
  let s := d*D
  have hsize : M = D*V₀ := by
    change (C.S.side N p).val = _
    simp [YM.Schedule.side, PNat.mul_coe, Nat.mul_comm]
  have hv : 0 < V₀ := (C.S.period p).property
  have htwo : 2 ≤ D*V₀ := hsize ▸ hM
  have htr : (diagTrace b (R^(D*V₀))).re-1 ≤ Real.exp (-Δ*(V₀:ℝ))/4096 := hsize ▸ htrace
  obtain ⟨_,_,he,hr,ho,hss⟩ := finiteSpectrum C N p hβ
  have hb := SparseStencil.band_of_diag_tail b o R _ he hr ho hss D V₀ d hv htwo Δ htr
  have hpos := SparseStencil.reInner_marked_nonneg b o R (normalizedClusterX C N p B l₀)
    _ he (fun i => (hr i).1) ho q hq s n ((n+2)*s) hb
  dsimp only
  rw [hmark]
  exact hpos

#print axioms finiteSparseVacuumOfTrace
end YangMills.PurityGap.Packet4.TopBridge
