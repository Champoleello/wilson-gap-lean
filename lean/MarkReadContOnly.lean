import CanonicalWilsonCycle
import MarkedWilsonCleanCut
import CompactRestCut

noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
namespace YangMills.PurityGap

variable {g : GaugeGroup} {L M : ℕ} [NeZero L] [NeZero M] {σ : Type*}
abbrev CutArgs (g : GaugeGroup) (L : ℕ) :=
  (SpatialConfiguration g L × SpatialConfiguration g L) × RibbonConfiguration g L

theorem balancedCont (β : ℝ) :
    Continuous (fun z : CutArgs g L => (balancedRibbonWeight β z.1.1 z.1.2 z.2 : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
    ((((continuous_sliceEnergy g L).comp continuous_fst.fst).add
      ((continuous_sliceEnergy g L).comp continuous_fst.snd)).div_const 2 |>.add (continuous_ribbonEnergy g L))))

theorem markedLocalCont (β : ℝ) (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (hr : ∀ j, Continuous fun z : CutArgs g L => read j z.1.1 z.1.2 z.2)
    (m : σ →₀ ℕ) (t : ZMod M) :
    Continuous fun z : CutArgs g L => (balancedRibbonWeight β z.1.1 z.1.2 z.2 : ℂ) *
      ribbonMonomial loc read m t z.1.1 z.1.2 z.2 := by
  apply (balancedCont β).mul
  apply continuous_finsetProd
  intro j hj
  exact (hr j).pow _

theorem markedMonomialCont (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (loc : σ → ZMod M)
    (read : σ → SpatialConfiguration g L → SpatialConfiguration g L → RibbonConfiguration g L → ℂ)
    (hr : ∀ j, Continuous fun z : CutArgs g L => read j z.1.1 z.1.2 z.2)
    (m : σ →₀ ℕ) (t : ZMod M) :
    Continuous fun z : SpatialConfiguration g L × SpatialConfiguration g L =>
      complexMarkedKernel β haar (ribbonMonomial loc read m t) z.1 z.2 := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (RibbonConfiguration g L) := Pi.opensMeasurableSpace
  exact markedCompactIntegralContinuous _ _ (markedLocalCont β loc read hr m t)

theorem orientedLinkCont (s : Spatial L) (i : Fin 4) :
    Continuous (fun z : CutArgs g L => orientedRibbonLink s i z.1.1 z.2) := by
  refine Fin.lastCases ?_ (fun d => ?_) i
  · simp only [orientedRibbonLink, Fin.lastCases_last]
    fun_prop
  · simp only [orientedRibbonLink, Fin.lastCases_castSucc]
    fun_prop

end YangMills.PurityGap
namespace YangMills
open PurityGap
theorem canonicalMarkContinuous {g : GaugeGroup} (C : YM.Family g.core) (N p : ℕ)
    {n : ℕ} (ts : Fin n → C.book.Token) (x : Fin n → Site (C.side N p)) (j : MarkIndex C ts) :
    Continuous fun z : CutArgs g (C.side N p).val => canonicalMarkRead C N p ts x j z.1.1 z.1.2 z.2 := by
  unfold canonicalMarkRead YM.Source.entry
  split
  · apply Continuous.star
    exact (((continuous_apply _).comp (continuous_apply _)).comp g.core.continuous_mat).comp
      (orientedLinkCont (g := g) (L := (C.side N p).val)
        (canonicalMarkLink C N p ts x j).1.1 (canonicalMarkLink C N p ts x j).2)
  · exact (((continuous_apply _).comp (continuous_apply _)).comp g.core.continuous_mat).comp
      (orientedLinkCont (g := g) (L := (C.side N p).val)
        (canonicalMarkLink C N p ts x j).1.1 (canonicalMarkLink C N p ts x j).2)

theorem publicWilsonDensityMeasurable {g : GaugeGroup} (l : ℕ+) (β : ℝ) :
    Measurable (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) := by
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Site l × Axis) := Finite.to_countable
  letI : OpensMeasurableSpace (Configuration g l) := Pi.opensMeasurableSpace
  apply Continuous.measurable
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  unfold plaquette Matrix.trace
  fun_prop

#print axioms canonicalMarkContinuous
#print axioms publicWilsonDensityMeasurable
end YangMills
