import RibbonCutTrace

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def cutRowOperator (K : X × X → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  Classical.epsilon fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ =>
    ∀ f : Lp ℂ 2 μ, (fun x => (A f) x) =ᵐ[μ] markedComplexRow μ K f

theorem cutRowOperator_unique (K : X × X → ℂ) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (h : ∀ f : Lp ℂ 2 μ, (fun x => (A f) x) =ᵐ[μ] markedComplexRow μ K f) :
    cutRowOperator μ K = A := by
  have hh : ∀ f : Lp ℂ 2 μ, (fun x => (cutRowOperator μ K f) x) =ᵐ[μ] markedComplexRow μ K f :=
    Classical.epsilon_spec (⟨A,h⟩ : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ∀ f : Lp ℂ 2 μ, (fun x => (T f) x) =ᵐ[μ] markedComplexRow μ K f)
  ext1 f
  exact Lp.ext ((hh f).trans (h f).symm)

theorem cleanWilsonCycleDiagonal {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M] {ι : Type*}
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := L) haar)))
    (K : ZMod M → WilsonSlice g L → WilsonSlice g L → ℂ)
    (hK : ∀ t, Continuous (fun z : WilsonSlice g L × WilsonSlice g L => K t z.1 z.2))
    (c : ZMod M) (hM : 3 ≤ M) (y : WilsonSlice g L)
    (hc : K c = fun x y => (publicWilsonKernel β haar x y : ℂ))
    (hc1 : K (c+1) = fun x y => (publicWilsonKernel β haar x y : ℂ)) :
    let μ := wilsonSpatialHaar (L := L) haar
    let J := fun z : WilsonSlice g L × WilsonSlice g L => (publicWilsonKernel β haar z.1 z.2 : ℂ)
    (∫ x : ZMod M → WilsonSlice g L, (∏ t, K t (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
      markedDiagonal μ e (cutRowOperator μ (restRibbonKernel μ K c hM y))
        (cutRowOperator μ (markedConvolution μ J J)) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  let μ := wilsonSpatialHaar (L := L) haar
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let J := fun z : WilsonSlice g L × WilsonSlice g L => (publicWilsonKernel β haar z.1 z.2 : ℂ)
  have hJ : Continuous J := Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint β hβ haar)
  let R := restRibbonKernel μ K c hM y
  have hR : Continuous R := restRibbonKernelCont μ K hK c hM y
  obtain ⟨A,B,hA,hB,ht⟩ := markedCompactWilsonTrace β hβ haar e R hR
  change _ = markedDiagonal μ e (cutRowOperator μ R) (cutRowOperator μ (markedConvolution μ J J))
  have hOpA := cutRowOperator_unique μ R A hA
  have hOpB := cutRowOperator_unique μ (markedConvolution μ J J) B hB
  exact (ribbonCutCycle μ K J hK hJ c hM y hc hc1).trans
    (ht.symm.trans (congrArg₂ (markedDiagonal μ e) hOpA.symm hOpB.symm))

#print axioms cutRowOperator_unique
#print axioms cleanWilsonCycleDiagonal
end YangMills.PurityGap
