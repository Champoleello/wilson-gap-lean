import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space
import PurityGapWilsonUniformV4
import PurityGapWilsonOperatorRepV4

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedHaarCoefficient (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (K : X → X → ℂ) (u v : Lp ℂ 2 μ)
    (hrep : (fun x => (A v) x) =ᵐ[μ] fun x => ∫ y, K x y * v y ∂μ)
    (hi : Integrable (fun z : X × X => (star (u z.1) * K z.1 z.2) * v z.2) (μ.prod μ)) :
    ⟪u, A v⟫_ℂ = ∫ z : X × X, (star (u z.1) * K z.1 z.2) * v z.2 ∂μ.prod μ := by
  rw [MeasureTheory.L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [RCLike.inner_apply, hx]
  simp only [mul_assoc, integral_const_mul]
  ac_rfl

#print axioms markedHaarCoefficient
end YangMills.PurityGap

namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Uniform error on the compact probability kernel is also an L² kernel error. -/
theorem markedHaarKernelL2Error (D : X × X → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hD : AEStronglyMeasurable D (μ.prod μ)) (hb : ∀ z, ‖D z‖ ≤ ε) :
    ∃ d : Lp ℂ 2 (μ.prod μ), (fun z => d z) =ᵐ[μ.prod μ] D ∧ ‖d‖ ≤ ε := by
  have hm := MemLp.of_bound (p := (2 : ENNReal)) hD ε (Filter.Eventually.of_forall hb)
  refine ⟨hm.toLp D, hm.coeFn_toLp, ?_⟩
  have hh : ∀ᵐ z ∂μ.prod μ, ‖(hm.toLp D) z‖ ≤ ε := by
    filter_upwards [hm.coeFn_toLp] with z hz
    rw [hz]
    exact hb z
  have hmass : measureUnivNNReal (μ.prod μ) = 1 := by
    unfold measureUnivNNReal
    simp
  simpa [hmass] using Lp.norm_le_of_ae_bound hε hh

#print axioms markedHaarKernelL2Error
end YangMills.PurityGap

namespace YangMills.PurityGap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem markedHaarRankOneTrace (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) (u v : E) :
    HasSum (fun i => ⟪b i, A (InnerProductSpace.rankOne ℂ u v (b i))⟫_ℂ)
      ⟪v, A u⟫_ℂ := by
  simpa only [InnerProductSpace.rankOne_apply, map_smul, inner_smul_right] using
    b.hasSum_inner_mul_inner v (A u)

#print axioms markedHaarRankOneTrace
end YangMills.PurityGap

namespace YangMills.PurityGap

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedHaarRankOneCycle (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (K : X → X → ℂ) (u v : Lp ℂ 2 μ)
    (hrep : (fun x => (A u) x) =ᵐ[μ] fun x => ∫ y, K x y * u y ∂μ)
    (hi : Integrable (fun z : X × X => (star (v z.1) * K z.1 z.2) * u z.2) (μ.prod μ)) :
    HasSum (fun i => ⟪b i, A (InnerProductSpace.rankOne ℂ u v (b i))⟫_ℂ)
      (∫ z : X × X, K z.1 z.2 * (u z.2 * star (v z.1)) ∂μ.prod μ) := by
  have hh := markedHaarRankOneTrace b A u v
  rw [markedHaarCoefficient μ A K v u hrep hi] at hh
  convert hh using 1
  apply integral_congr_ae
  filter_upwards with z
  ac_rfl

#print axioms markedHaarRankOneCycle
end YangMills.PurityGap

namespace YangMills.PurityGap

theorem markedWilsonTaylorKernelL2 {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (N : ℕ) (hN : dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    let μ : Measure (Spatial L × Fin 3 → g.image) := Measure.pi fun _ => haar
    let D : (Spatial L × Fin 3 → g.image) × (Spatial L × Fin 3 → g.image) → ℂ :=
      fun z => ((publicWilsonKernel β haar z.1 z.2 - WilsonTaylorTrunc β haar N z.1 z.2 : ℝ) : ℂ)
    AEStronglyMeasurable D (μ.prod μ) →
    ∃ d : Lp ℂ 2 (μ.prod μ), (fun z => d z) =ᵐ[μ.prod μ] D ∧
      ‖d‖ ≤ (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  dsimp only
  intro hm
  have he : 0 ≤ (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
    unfold dotEnvelope
    positivity
  apply markedHaarKernelL2Error _ _ _ he hm
  intro z
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact WilsonTaylorTrunc_uniform_error β hβ haar N hN z.1 z.2

#print axioms markedWilsonTaylorKernelL2
end YangMills.PurityGap

namespace YangMills.PurityGap

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedHaarHSEstimate (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (p : ι × ι → Lp ℂ 2 (μ.prod μ)) (hp : Orthonormal ℂ p)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (k : Lp ℂ 2 (μ.prod μ))
    (hcoeff : ∀ ij : ι × ι, ⟪b ij.1, A (b ij.2)⟫_ℂ = ⟪p ij, k⟫_ℂ) :
    Summable (fun ij : ι × ι => ‖⟪b ij.1, A (b ij.2)⟫_ℂ‖ ^ 2) ∧
      (∑' ij : ι × ι, ‖⟪b ij.1, A (b ij.2)⟫_ℂ‖ ^ 2) ≤ ‖k‖ ^ 2 := by
  simp_rw [hcoeff]
  exact ⟨hp.inner_products_summable k, hp.tsum_inner_products_le k⟩

#print axioms markedHaarHSEstimate
end YangMills.PurityGap

namespace YangMills.PurityGap

theorem markedWilsonTaylorKernelL2_actual {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    (N : ℕ) (hN : dotEnvelope (g := g) (L := L) β / ((N+1 : ℕ) : ℝ) ≤ 1/2) :
    let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
    let D : WilsonSlice g L × WilsonSlice g L → ℂ :=
      fun z => ((publicWilsonKernel β haar z.1 z.2 - WilsonTaylorTrunc β haar N z.1 z.2 : ℝ) : ℂ)
    ∃ d : Lp ℂ 2 (μ.prod μ), (fun z => d z) =ᵐ[μ.prod μ] D ∧
      ‖d‖ ≤ (dotEnvelope (g := g) (L := L) β)^N / N.factorial * 2 := by
  dsimp only
  apply markedWilsonTaylorKernelL2 β hβ haar N hN
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  exact (Complex.continuous_ofReal.comp
    ((continuous_publicWilsonKernel_joint (L := L) β hβ haar).sub
      (continuous_wilsonTaylorTrunc_joint (L := L) β hβ haar N))).aestronglyMeasurable

#print axioms markedWilsonTaylorKernelL2_actual
end YangMills.PurityGap
