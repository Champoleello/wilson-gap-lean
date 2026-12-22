import CompactRestCut
import MarkedCompactWilsonTrace

noncomputable section
open MeasureTheory
namespace YangMills.PurityGap

variable {M : ℕ} [NeZero M] {X : Type*}

abbrev cutSites (c : ZMod M) := {t : ZMod M // t ≠ c+1}
def cutLast (c : ZMod M) (hM : 3 ≤ M) : cutSites c :=
  ⟨c+1+1, (markedAtLeastThreeEndpoints hM c).2.2⟩
def cutFirst (c : ZMod M) (hM : 3 ≤ M) : {t : cutSites c // t ≠ cutLast c hM} :=
  ⟨⟨c,(markedAtLeastThreeEndpoints hM c).1.symm⟩,
    fun he => (markedAtLeastThreeEndpoints hM c).2.1 (congrArg Subtype.val he).symm⟩
def restRibbonPath (K : ZMod M → X → X → ℂ) (c : ZMod M) (y : X)
    (x : cutSites c → X) : ℂ :=
  let u := restoreMarkedSlice (c+1) x y
  ∏ t ∈ (Finset.univ.erase c).erase (c+1), K t (u t) (u (t+1))

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [SecondCountableTopology X] [FirstCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def restRibbonKernel (K : ZMod M → X → X → ℂ) (c : ZMod M) (hM : 3 ≤ M) (y : X) (z : X × X) :=
  markedRestKernel μ (cutLast c hM) (cutFirst c hM) (restRibbonPath K c y) z.1 z.2

theorem restRibbonPathCont (K : ZMod M → X → X → ℂ)
    (hK : ∀ t, Continuous (fun z : X × X => K t z.1 z.2)) (c : ZMod M) (y : X) :
    Continuous (restRibbonPath K c y) := by
  let hu : Continuous (fun x : cutSites c → X => restoreMarkedSlice (c+1) x y) :=
    (continuous_restoreMarkedSlice (c+1)).comp (continuous_id.prodMk continuous_const)
  apply continuous_finsetProd
  intro t _
  exact (hK t).comp (((continuous_apply t).comp hu).prodMk ((continuous_apply (t+1)).comp hu))

theorem restRibbonKernelCont (K : ZMod M → X → X → ℂ)
    (hK : ∀ t, Continuous (fun z : X × X => K t z.1 z.2)) (c : ZMod M) (hM : 3 ≤ M) (y : X) :
    Continuous (restRibbonKernel μ K c hM y) :=
  markedRestKernelContinuous μ _ _ _ (restRibbonPathCont K hK c y)

theorem ribbonCutCycle (K : ZMod M → X → X → ℂ) (J : X × X → ℂ)
    (hK : ∀ t, Continuous (fun z : X × X => K t z.1 z.2)) (hJ : Continuous J)
    (c : ZMod M) (hM : 3 ≤ M) (y : X)
    (hc : K c = fun x y => J (x,y)) (hc1 : K (c+1) = fun x y => J (x,y)) :
    (∫ x : ZMod M → X, (∏ t, K t (x t) (x (t+1))) ∂Measure.pi (fun _ => μ)) =
      ∫ z : X × X, restRibbonKernel μ K c hM y z * markedConvolution μ J J (z.2,z.1) ∂μ.prod μ := by
  letI : Countable (cutSites c) := Finite.to_countable
  letI : OpensMeasurableSpace (cutSites c → X) := Pi.opensMeasurableSpace
  have hc0 := (markedAtLeastThreeEndpoints hM c).1
  have hca := hc0.symm
  have hcb := (markedAtLeastThreeEndpoints hM c).2.2
  have hC : Continuous (markedConvolution μ J J) :=
    markedCompactIntegralContinuous μ (fun z : (X × X) × X => J (z.1.1,z.2) * J (z.2,z.1.2))
      ((hJ.comp (continuous_fst.fst.prodMk continuous_snd)).mul
       (hJ.comp (continuous_snd.prodMk continuous_fst.snd)))
  rw [markedCleanArcIntegration μ K J c hc0 hc hc1 y]
  · have hh := compactRestCut μ (cutLast c hM) (cutFirst c hM) (restRibbonPath K c y)
      (markedConvolution μ J J) (restRibbonPathCont K hK c y) hC
    convert hh using 1
    apply integral_congr_ae
    filter_upwards with x
    simp [restRibbonPath, restoreMarkedSlice, hca, hcb, cutFirst, cutLast]
    rfl
  · apply cutIntegrable
    apply continuous_finsetProd
    intro t _
    have hu := continuous_restoreMarkedSlice (X := X) (c+1)
    exact (hK t).comp (((continuous_apply t).comp hu).prodMk ((continuous_apply (t+1)).comp hu))

#print axioms ribbonCutCycle
end YangMills.PurityGap
