import MarkedKernelTraceBound
import MarkedKernelLinearity

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped InnerProductSpace
namespace YangMills.PurityGap

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def markedDiagonal (b : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ℂ :=
  ∑' i, ⟪b i, A (B (b i))⟫_ℂ

theorem markedKernelTraceDifference (e : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (K J H : X × X → ℂ) (hK : Measurable K) (hJ : Measurable J) (hH : Measurable H)
    (a c d ε : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (ka : ∀ z, ‖K z‖ ≤ a) (jc : ∀ z, ‖J z‖ ≤ c)
    (bh : ∀ z, ‖H z‖ ≤ d) (err : ∀ z, ‖J z - H z‖ ≤ ε) :
    let A := markedComplexKernelOp μ K hK a ha ka
    let B := markedComplexKernelOp μ J hJ c hc jc
    let D := markedComplexKernelOp μ H hH d hd bh
    ‖markedDiagonal μ e A B - markedDiagonal μ e A D‖ ≤
      ‖(markedKernelMem μ K hK a ka).toLp K‖ * ε := by
  dsimp only
  let A := markedComplexKernelOp μ K hK a ha ka
  let B := markedComplexKernelOp μ J hJ c hc jc
  let D := markedComplexKernelOp μ H hH d hd bh
  change ‖markedDiagonal μ e A B - markedDiagonal μ e A D‖ ≤ _
  have hsA := (markedComplexKernelHS μ K hK a ha ka e).1
  have hsB := (markedComplexKernelHS μ J hJ c hc jc e).1
  have hsD := (markedComplexKernelHS μ H hH d hd bh e).1
  let sw : ι × ι ≃ ι × ι := Equiv.prodComm ι ι
  have s₁ := (markedHilbertParseval e A B hsA (sw.summable_iff.mpr hsB)).1.of_norm
  have s₂ := (markedHilbertParseval e A D hsA (sw.summable_iff.mpr hsD)).1.of_norm
  have hdiff (i : ι) :
      ⟪e i, A (B (e i))⟫_ℂ - ⟪e i, A (D (e i))⟫_ℂ =
        ⟪e i, A ((B-D) (e i))⟫_ℂ := by
    change _ = ⟪e i, A (B (e i) - D (e i))⟫_ℂ
    rw [map_sub A, inner_sub_right]
  let F := markedComplexKernelOp μ (fun z => J z - H z) (hJ.sub hH) ε hε err
  have hFD : B - D = F := markedKernelSub μ J H hJ hH c d ε hc hd hε jc bh err
  have htd : markedDiagonal μ e A B - markedDiagonal μ e A D = markedDiagonal μ e A F :=
    (s₁.tsum_sub s₂).symm.trans
      ((tsum_congr hdiff).trans (congrArg (markedDiagonal μ e A) hFD))
  calc
    _ = ‖markedDiagonal μ e A F‖ := congrArg norm htd
    _ ≤ ‖(markedKernelMem μ K hK a ka).toLp K‖ *
        ‖(markedKernelMem μ (fun z => J z - H z) (hJ.sub hH) ε err).toLp _‖ :=
      markedKernelTraceBound μ e K (fun z => J z - H z) hK (hJ.sub hH) a ε ha hε ka err
    _ ≤ _ := ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hh : ∀ᵐ z ∂μ.prod μ, ‖((markedKernelMem μ (fun z => J z - H z) (hJ.sub hH) ε err).toLp _) z‖ ≤ ε := by
    filter_upwards [(markedKernelMem μ (fun z => J z - H z) (hJ.sub hH) ε err).coeFn_toLp] with z hz
    rw [hz]
    exact err z
  have hm : measureUnivNNReal (μ.prod μ) = 1 := by unfold measureUnivNNReal; simp
  simpa [hm] using Lp.norm_le_of_ae_bound hε hh

#print axioms markedKernelTraceDifference
end YangMills.PurityGap
