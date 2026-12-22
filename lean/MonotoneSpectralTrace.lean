import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

open Filter
open scoped ENNReal BigOperators Topology
namespace YangMills.PurityGap

/-- Zero-padded ordered eigenvalues can be indexed by ℕ at every rank. -/
theorem monotoneSpectralTrace (a : ℕ → ℕ → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (P : ℕ) (_hP : 2 ≤ P) (ha : ∀ k, Monotone (fun n => a n k))
    (hb : ∀ k, (⨆ n, a n k) = b k) :
    Tendsto (fun n => ∑' k, (a n k)^P) atTop (𝓝 (∑' k, (b k)^P)) := by
  let F : ℕ → ℝ≥0∞ := fun n => ∑' k, (a n k)^P
  have hm : Monotone F := fun _ _ h => ENNReal.tsum_le_tsum fun k => pow_le_pow_left' (ha k h) _
  have hs : (⨆ n, F n) = ∑' k, (b k)^P := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.tsum_le_tsum fun k =>
        pow_le_pow_left' (hb k ▸ le_iSup (fun n => a n k) n) _
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro s
      have hsum : Tendsto (fun n => ∑ k ∈ s, (a n k)^P) atTop (𝓝 (∑ k ∈ s, (b k)^P)) := by
        apply tendsto_finsetSum
        intro k _
        exact ((ENNReal.continuous_pow P).tendsto (b k)).comp (hb k ▸ tendsto_atTop_iSup (ha k))
      apply le_of_tendsto hsum
      exact Eventually.of_forall fun n => (ENNReal.sum_le_tsum s).trans (le_iSup F n)
  exact hs ▸ tendsto_atTop_iSup hm

end YangMills.PurityGap
#print axioms YangMills.PurityGap.monotoneSpectralTrace
