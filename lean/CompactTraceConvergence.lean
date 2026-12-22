import CompactThresholdFinite
import SelectedSpectralCuts
import MonotoneSpectralTrace

noncomputable section
open scoped ENNReal InnerProductSpace Topology
open Filter
namespace YangMills.PurityGap

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure PositiveSpectralData (T : H →L[ℝ] H) where
  J : ℝ → Type u
  B : HilbertBasis (Σ i, J i) ℝ H
  positive : ∀ p : (Σ i, J i), 0 ≤ p.1
  eigen : ∀ p : (Σ i, J i), T (B p) = p.1 • B p
  finiteAbove : ∀ ε > 0, {p : (Σ i, J i) | ε ≤ p.1}.Finite

def compactSpectralData (T : H →L[ℝ] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x : H, 0 ≤ inner ℝ x (T x)) : PositiveSpectralData T :=
  Classical.choice (by
    obtain ⟨J,B,hB,hfin⟩ := compactPositiveFiniteMultiplicity T hc hs hp
    exact ⟨⟨J,B,fun p => (hB p).1,fun p => (hB p).2,hfin⟩⟩)

def PositiveSpectralData.value {T : H →L[ℝ] H} (D : PositiveSpectralData T) :=
  paddedEigenvalue (fun p : (Σ i, D.J i) => p.1) D.finiteAbove

theorem dataValueCompare {S T : H →L[ℝ] H} (DS : PositiveSpectralData S)
    (DT : PositiveSpectralData T) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x : H, inner ℝ x (S x) ≤ inner ℝ x (T x) + δ * ‖x‖^2) :
    DS.value k ≤ DT.value k + δ := by
  exact compareSelectedEigenvalues DT.B T _ DT.finiteAbove DT.eigen
    DS.B S _ DS.finiteAbove DS.eigen k hδ h

theorem compactMonotoneSpectralTrace (A : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H)
    (hAc : ∀ n, IsCompactOperator (A n)) (hAs : ∀ n, (A n).IsSymmetric)
    (hAp : ∀ n (x : H), 0 ≤ inner ℝ x (A n x))
    (hTc : IsCompactOperator T) (hTs : T.IsSymmetric)
    (hTp : ∀ x : H, 0 ≤ inner ℝ x (T x))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hlim : Tendsto δ atTop (𝓝 0))
    (hmono : ∀ n m, n ≤ m → ∀ x : H, inner ℝ x (A n x) ≤ inner ℝ x (A m x))
    (hupper : ∀ n (x : H), inner ℝ x (A n x) ≤ inner ℝ x (T x))
    (hlower : ∀ n (x : H), inner ℝ x (T x) ≤ inner ℝ x (A n x) + δ n * ‖x‖^2)
    (P : ℕ) (hP : 2 ≤ P) :
    let a n := (compactSpectralData (A n) (hAc n) (hAs n) (hAp n)).value
    let b := (compactSpectralData T hTc hTs hTp).value
    (∀ k, Monotone (fun n => a n k) ∧ Tendsto (fun n => a n k) atTop (𝓝 (b k))) ∧
    Monotone (fun n => ∑' k, (ENNReal.ofReal (a n k))^P) ∧
    Tendsto (fun n => ∑' k, (ENNReal.ofReal (a n k))^P) atTop
      (𝓝 (∑' k, (ENNReal.ofReal (b k))^P)) := by
  dsimp only
  let DA n := compactSpectralData (A n) (hAc n) (hAs n) (hAp n)
  let DT := compactSpectralData T hTc hTs hTp
  let a n := (DA n).value
  let b := DT.value
  have hm (k : ℕ) : Monotone (fun n => a n k) := by
    intro n m hnm
    simpa using dataValueCompare (DA n) (DA m) k (δ := 0) le_rfl (by simpa using hmono n m hnm)
  have hc (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 (b k)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n => b k - δ n) (h := fun _ => b k)
    · simpa using tendsto_const_nhds.sub hlim (a := b k)
    · exact tendsto_const_nhds
    · intro n
      exact sub_le_iff_le_add.mpr (dataValueCompare DT (DA n) k (hδ n) (hlower n))
    · intro n
      simpa using dataValueCompare (DA n) DT k (δ := 0) le_rfl (by simpa using hupper n)
  have hf (k : ℕ) : Monotone (fun n => ENNReal.ofReal (a n k)) :=
    fun _ _ hnm => ENNReal.ofReal_le_ofReal (hm k hnm)
  refine ⟨fun k => ⟨hm k,hc k⟩, ?_, ?_⟩
  · intro n m hnm
    exact ENNReal.tsum_le_tsum fun k => pow_le_pow_left' (hf k hnm) _
  · apply monotoneSpectralTrace (fun n k => ENNReal.ofReal (a n k))
      (fun k => ENNReal.ofReal (b k)) P hP hf
    intro k
    exact iSup_eq_of_tendsto (hf k) ((ENNReal.continuous_ofReal.tendsto (b k)).comp (hc k))

end YangMills.PurityGap
#print axioms YangMills.PurityGap.dataValueCompare
#print axioms YangMills.PurityGap.compactMonotoneSpectralTrace
