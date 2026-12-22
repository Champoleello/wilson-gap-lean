import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.ENNReal.BigOperators
import GramL2Factorization
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import CompactThresholdFinite
import PositiveSpectralSelection

noncomputable section
open scoped InnerProductSpace
open Set
namespace YangMills.PurityGap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem eigenbasisFiberFinrank (T : H →L[ℝ] H) (hs : T.IsSymmetric)
    (B : HilbertBasis ι ℝ H) (eig : ι → ℝ)
    (he : ∀ i, T (B i) = eig i • B i) (r : ℝ)
    (hf : {i | eig i = r}.Finite) :
    Nat.card {i | eig i = r} = Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) := by
  classical
  let W := Module.End.eigenspace T.toLinearMap r
  let I := {i | eig i = r}
  letI : IsClosed (W : Set H) := ContinuousLinearMap.isClosed_eigenspace T r
  letI : Fintype I := hf.fintype
  let v : I → W := fun i => ⟨B i,Module.End.mem_eigenspace_iff.mpr (i.property ▸ he i)⟩
  have hv : Orthonormal ℝ v := ⟨fun i => B.orthonormal.norm_eq_one i, fun _ _ h =>
    B.orthonormal.inner_eq_zero (fun hh => h (Subtype.ext hh))⟩
  have hbot : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hTx : T (x : H) = r • (x : H) := Module.End.mem_eigenspace_iff.mp x.property
    have hxB (i : ι) : inner ℝ (B i) (x : H) = 0 := by
      by_cases hz : eig i = r
      · have hk : inner ℝ (v ⟨i,hz⟩) x = 0 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (mem_range_self (⟨i,hz⟩ : I))) hx
        exact hk
      · have hh := hs (B i) (x : H)
        change inner ℝ (T (B i)) (x : H) = inner ℝ (B i) (T x) at hh
        rw [he i,hTx,real_inner_smul_left,inner_smul_right] at hh
        exact (mul_eq_zero.mp (show (eig i-r) * inner ℝ (B i) (x : H) = 0 by
          rw [sub_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hz)
    have hsum := B.hasSum_inner_mul_inner (x : H) (x : H)
    simp only [hxB, mul_zero] at hsum
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (inner_self_eq_zero.mp (hsum.unique hasSum_zero)))
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hbot
  rw [Nat.card_eq_fintype_card]
  exact (Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis).symm

def selectedPositiveFiberEquiv {I : Type*} (eig : I → ℝ)
    (hf : ∀ t > 0, {i | t ≤ eig i}.Finite) {r : ℝ} (hr : 0 < r) :
    {n : ℕ | paddedEigenvalue eig hf n = r} ≃ {i : I | eig i = r} := by
  classical
  have pick (n : {n : ℕ | paddedEigenvalue eig hf n = r}) :
      ∃ i, nextPositive eig hf (selectedThrough eig hf n) = some i ∧ eig i = r := by
    have h := n.property
    change (nextPositive eig hf (selectedThrough eig hf n)).elim 0 eig = r at h
    cases hn : nextPositive eig hf (selectedThrough eig hf n) with
    | none => exact (hr.ne' (by simpa only [hn,Option.elim_none] using h.symm)).elim
    | some i => exact ⟨i,rfl,by simpa only [hn,Option.elim_some] using h⟩
  let f : {n : ℕ | paddedEigenvalue eig hf n = r} → {i : I | eig i = r} :=
    fun n => ⟨(pick n).choose, (pick n).choose_spec.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro n m h
    apply Subtype.ext
    have heq : (pick n).choose = (pick m).choose := congrArg Subtype.val h
    rcases lt_trichotomy n.val m.val with hh | hh | hh
    · exact (picks_ne_of_lt eig hf hh (pick n).choose_spec.1 (pick m).choose_spec.1 heq).elim
    · exact hh
    · exact (picks_ne_of_lt eig hf hh (pick m).choose_spec.1 (pick n).choose_spec.1 heq.symm).elim
  · intro i
    obtain ⟨n,hn⟩ := everyPositivePicked eig hf (i := i.val) (by rwa [i.property])
    have hn' : paddedEigenvalue eig hf n = r := by rw [paddedEigenvalue,hn]; exact i.property
    refine ⟨⟨n,hn'⟩,Subtype.ext ?_⟩
    exact Option.some.inj ((pick ⟨n,hn'⟩).choose_spec.1.symm.trans hn)

theorem selectedPositiveMultiplicity (T : H →L[ℝ] H) (hs : T.IsSymmetric)
    (B : HilbertBasis ι ℝ H) (eig : ι → ℝ)
    (he : ∀ i, T (B i) = eig i • B i)
    (hf : ∀ t > 0, {i | t ≤ eig i}.Finite) {r : ℝ} (hr : 0 < r) :
    Nat.card {n : ℕ | paddedEigenvalue eig hf n = r} =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) := by
  rw [Nat.card_congr (selectedPositiveFiberEquiv eig hf hr)]
  exact eigenbasisFiberFinrank T hs B eig he r ((hf r hr).subset (fun _ h => le_of_eq h.symm))

open scoped ENNReal

theorem spectralPowerSumOfCounts {J K : Type*} (a : J → ℝ) (b : K → ℝ)
    (P : ℕ) (hP : 0 < P)
    (hfa : ∀ r > 0, {i | a i = r}.Finite) (hfb : ∀ r > 0, {i | b i = r}.Finite)
    (hcard : ∀ r > 0, Nat.card {i | a i = r} = Nat.card {i | b i = r}) :
    (∑' i, (ENNReal.ofReal (a i))^P) = ∑' i, (ENNReal.ofReal (b i))^P := by
  classical
  rw [← (Equiv.sigmaFiberEquiv a).tsum_eq, ← (Equiv.sigmaFiberEquiv b).tsum_eq,
    ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  have ha (i : {i | a i = r}) : a ((Equiv.sigmaFiberEquiv a) ⟨r,i⟩) = r := i.property
  have hb (i : {i | b i = r}) : b ((Equiv.sigmaFiberEquiv b) ⟨r,i⟩) = r := i.property
  simp only [ha,hb]
  by_cases hr : 0 < r
  · letI : Fintype {i | a i = r} := (hfa r hr).fintype
    letI : Fintype {i | b i = r} := (hfb r hr).fintype
    have h := hcard r hr
    simp only [Nat.card_eq_fintype_card] at h
    exact (Fintype.equivOfCardEq h).tsum_eq (fun _ : {i | b i = r} => (ENNReal.ofReal r)^P)
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hr), Nat.ne_of_gt hP]

theorem matrixEigenvaluesFiberFinrank {J : Type*} [Fintype J] [DecidableEq J]
    (G : Matrix J J ℝ) (hG : G.IsHermitian) {r : ℝ} (hr : r ≠ 0) :
    Nat.card {i | hG.eigenvalues i = r} =
      Module.finrank ℝ (Module.End.eigenspace G.mulVecLin r) := by
  let S := (Matrix.toEuclideanLin G).toContinuousLinearMap
  have hs : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  have he (i : J) : S (hG.eigenvectorBasis.toHilbertBasis i) =
      hG.eigenvalues i • hG.eigenvectorBasis.toHilbertBasis i := by
    change Matrix.toEuclideanLin G (hG.eigenvectorBasis.toHilbertBasis i) = _
    rw [show (hG.eigenvectorBasis.toHilbertBasis i) = hG.eigenvectorBasis i by
      exact congrFun hG.eigenvectorBasis.coe_toHilbertBasis i]
    apply (WithLp.linearEquiv 2 ℝ (J → ℝ)).injective
    exact hG.mulVec_eigenvectorBasis i
  have hh := eigenbasisFiberFinrank S hs hG.eigenvectorBasis.toHilbertBasis
    hG.eigenvalues he r (Set.toFinite _)
  let e := WithLp.linearEquiv 2 ℝ (J → ℝ)
  let F := e.toLinearMap
  let Q := S.toLinearMap.comp e.symm.toLinearMap
  have h1 : Q.comp F = S.toLinearMap := by ext x; simp [Q,F]
  have h2 : F.comp Q = G.mulVecLin := by ext x; rfl
  rw [hh, ← h1, ← h2]
  exact nonzeroCompositionMultiplicity F Q r hr

open MeasureTheory

theorem featureGramPSD {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
    (μ : Measure X) (φ : J → X → ℝ) (hp : ∀ i, MemLp (φ i) 2 μ) :
    (featureGram μ φ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [featureGram, mul_comm]
  · intro c
    let u : J → Lp ℝ 2 μ := fun i => (hp i).toLp (φ i)
    have h := analysisSynthesis μ u
    change _ = (featureGram μ (fun i x => ((hp i).toLp (φ i)) x)).mulVecLin at h
    rw [featureGram_toLp μ φ hp] at h
    change 0 ≤ dotProduct (star c) ((featureGram μ φ).mulVecLin c)
    rw [← h]
    change 0 ≤ ∑ i, star (c i) * inner ℝ (u i) (featureSynthesis μ u c)
    have hh : 0 ≤ inner ℝ (featureSynthesis μ u c) (featureSynthesis μ u c) := real_inner_self_nonneg
    conv at hh => rhs; lhs; rw [show featureSynthesis μ u c = ∑ i, c i • u i by rfl]
    simpa [sum_inner, real_inner_smul_left] using hh

theorem finiteGramTraceSelected {X J I : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : J → X → ℝ)
    (hp : ∀ i, MemLp (φ i) 2 μ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T = featureOperator μ Finset.univ (fun i => (hp i).toLp (φ i)))
    (hs : T.IsSymmetric) (B : HilbertBasis I ℝ (Lp ℝ 2 μ)) (eig : I → ℝ)
    (he : ∀ i, T (B i) = eig i • B i)
    (hf : ∀ t > 0, {i | t ≤ eig i}.Finite) (P : ℕ) (hP : 0 < P) :
    ENNReal.ofReal (Matrix.trace (featureGram μ φ ^ P)) =
       ∑' n, (ENNReal.ofReal (paddedEigenvalue eig hf n))^P := by
  have hG := featureGramPSD μ φ hp
  rw [matrixHermitianTracePow _ hG.1 P,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hG.eigenvalues_nonneg i) _)]
  simp_rw [ENNReal.ofReal_pow (hG.eigenvalues_nonneg _)]
  rw [← tsum_fintype (L := SummationFilter.unconditional J) (f := fun i : J => (ENNReal.ofReal (hG.1.eigenvalues i))^P)]
  apply spectralPowerSumOfCounts _ _ P hP
  · intro r hr
    exact Set.toFinite _
  · intro r hr
    letI : Finite {i | eig i = r} := finite_coe_iff.mpr ((hf r hr).subset (fun _ h => le_of_eq h.symm))
    exact finite_coe_iff.mp (Finite.of_injective _ (selectedPositiveFiberEquiv eig hf hr).injective)
  · intro r hr
    rw [matrixEigenvaluesFiberFinrank _ hG.1 hr.ne',
      selectedPositiveMultiplicity T hs B eig he hf hr, hT]
    exact featureGramNonzeroMultiplicity μ φ hp r hr.ne'

end YangMills.PurityGap
#print axioms YangMills.PurityGap.eigenbasisFiberFinrank
#print axioms YangMills.PurityGap.selectedPositiveFiberEquiv
#print axioms YangMills.PurityGap.selectedPositiveMultiplicity

#print axioms YangMills.PurityGap.spectralPowerSumOfCounts

#print axioms YangMills.PurityGap.matrixEigenvaluesFiberFinrank

#print axioms YangMills.PurityGap.finiteGramTraceSelected

#print axioms YangMills.PurityGap.featureGramPSD
