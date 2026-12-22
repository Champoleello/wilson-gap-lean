import Mathlib.Analysis.Matrix.Spectrum
import KernelL2Norm
import GramGeneralTrace
import GramNonzeroSpectrum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open scoped ENNReal InnerProductSpace BigOperators
open MeasureTheory
namespace YangMills.PurityGap

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
  (μ : Measure X)

def featureSynthesis (u : J → Lp ℝ 2 μ) : (J → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  Fintype.linearCombination ℝ u

def featureAnalysis (u : J → Lp ℝ 2 μ) : Lp ℝ 2 μ →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi fun i => innerₛₗ ℝ (u i)

theorem synthesisAnalysis (u : J → Lp ℝ 2 μ) :
    (featureSynthesis μ u).comp (featureAnalysis μ u) =
      (featureOperator μ Finset.univ u).toLinearMap := by
  ext f
  simp [featureSynthesis, featureAnalysis, featureOperator, Fintype.linearCombination_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.sum_apply]

theorem analysisSynthesis (u : J → Lp ℝ 2 μ) :
    (featureAnalysis μ u).comp (featureSynthesis μ u) =
      (featureGram μ (fun i x => u i x)).mulVecLin := by
  apply LinearMap.ext
  intro c
  funext i
  simp [featureSynthesis, featureAnalysis, featureGram, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Fintype.linearCombination_apply, inner_sum, inner_smul_right,
    L2.inner_def, Real.inner_apply, mul_comm]

theorem featureGram_toLp (φ : J → X → ℝ) (hp : ∀ i, MemLp (φ i) 2 μ) :
    featureGram μ (fun i x => ((hp i).toLp (φ i)) x) = featureGram μ φ := by
  ext i j
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hp i), MemLp.coeFn_toLp (hp j)] with x hi hj
  change ((hp i).toLp (φ i)) x * ((hp j).toLp (φ j)) x = φ i x * φ j x
  rw [hi,hj]

theorem featureGramNonzeroMultiplicity [IsProbabilityMeasure μ]
    (φ : J → X → ℝ) (hp : ∀ i, MemLp (φ i) 2 μ)
    (r : ℝ) (hr : r ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace ((featureGram μ φ).mulVecLin) r) =
    Module.finrank ℝ (Module.End.eigenspace
      ((featureOperator μ Finset.univ (fun i => (hp i).toLp (φ i))).toLinearMap) r) := by
  let u := fun i => (hp i).toLp (φ i)
  have hg := analysisSynthesis μ u
  change _ = (featureGram μ (fun i x => ((hp i).toLp (φ i)) x)).mulVecLin at hg
  rw [featureGram_toLp μ φ hp] at hg
  rw [← hg, ← synthesisAnalysis]
  exact nonzeroCompositionMultiplicity (featureSynthesis μ u) (featureAnalysis μ u) r hr

theorem matrixHermitianTracePow (G : Matrix J J ℝ) (hG : G.IsHermitian) (P : ℕ) :
    Matrix.trace (G ^ P) = ∑ i, (hG.eigenvalues i)^P := by
  conv_lhs => rw [hG.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.synthesisAnalysis
#print axioms YangMills.PurityGap.analysisSynthesis
#print axioms YangMills.PurityGap.featureGram_toLp
#print axioms YangMills.PurityGap.featureGramNonzeroMultiplicity

#print axioms YangMills.PurityGap.matrixHermitianTracePow
