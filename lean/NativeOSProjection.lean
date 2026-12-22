import NativeOSCutoff
import YM.EveryPhase.Projection
import YM.Phase.Unique

noncomputable section
namespace YangMills.PurityGap.NativeOSCutoff
open Filter Set Function MeasureTheory YM YM.OS YM.OS.Cluster YM.EveryPhase
open scoped unitInterval Topology InnerProductSpace NNReal

def transferCoordinate (p : E4) : I :=
  ⟨Real.exp (-(2:ℝ) * max (p timeAxis) 0), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right ..))⟩

private theorem coord_measurable : Measurable transferCoordinate := by
  apply Measurable.subtype_mk
  exact (Real.continuous_exp.comp (continuous_const.mul
    (Mink.clock_cont.max continuous_const))).measurable

variable {H : Hilbert}
def transferMeasure (T : Semigroup H timeAxis) (x : H) : Measure I :=
  (T.ℚmeasure.diagonal x).map transferCoordinate

instance (T : Semigroup H timeAxis) (x : H) : IsFiniteMeasure (transferMeasure T x) :=
  Measure.isFiniteMeasure_map _ _

private theorem moment_current {G : Gauge} {L : Register G} {S : Table L}
    (V : Chamber S timeAxis) (b : Future L timeAxis) (n : ℕ) :
    (∫ y : I, (y:ℝ)^n ∂transferMeasure V.flow (V.GNS.plant b)) = (current S b n).re := by
  let T := V.flow
  let x := V.GNS.plant b
  let t : ℝ≥0 := n
  let P := T.ℚmeasure.diagonal x
  have he : (∫ y : I, (y:ℝ)^n ∂transferMeasure T x) = ∫ p, boltz (t+t) p ∂P := by
    unfold transferMeasure
    have hc : Continuous (fun y : I => (y:ℝ)^n) := by fun_prop
    rw [integral_map coord_measurable.aemeasurable hc.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [T.bright x] with p hp
    change Real.exp (-(2:ℝ) * max (p timeAxis) 0) ^ n =
      Real.exp (-(↑(t+t):ℝ) * p timeAxis)
    rw [max_eq_left hp, ← Real.exp_nat_mul, NNReal.coe_add]
    congr 1
    simp [t]
    ring
  rw [he, ← Complex.ofReal_re (∫ p, boltz (t+t) p ∂P),
    ← boltzmann T x (t+t), magnitude V b n]
  rw [T.time, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, T.sym,
    inner_self_eq_norm_sq_to_K]
  exact congrArg Complex.re (Complex.ofReal_pow ‖(T.E t) x‖ 2).symm

def energyBand (Δ : ℝ) : Set E4 := {p | 0 < p timeAxis ∧ p timeAxis < Δ}

private theorem energyBand_m (Δ : ℝ) : MeasurableSet (energyBand Δ) :=
  ((isOpen_lt continuous_const Mink.clock_cont).inter (isOpen_lt Mink.clock_cont continuous_const)).measurableSet

private theorem transferMeasure_band_eq (T : Semigroup H timeAxis) (x : H) (Δ : ℝ) :
    transferMeasure T x (interval (Real.exp (-(2:ℝ)*Δ)) 1) = T.ℚmeasure.diagonal x (energyBand Δ) := by
  have hI : MeasurableSet (interval (Real.exp (-(2:ℝ)*Δ)) 1) :=
    ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)).measurableSet
  have pre : transferCoordinate ⁻¹' interval (Real.exp (-(2:ℝ)*Δ)) 1 = energyBand Δ := by
    ext p
    change (Real.exp (-(2:ℝ)*Δ) < Real.exp (-(2:ℝ)*max (p timeAxis) 0) ∧
      Real.exp (-(2:ℝ)*max (p timeAxis) 0) < 1) ↔ _
    rw [Real.exp_lt_exp, Real.exp_lt_one_iff]
    change _ ↔ 0 < p timeAxis ∧ p timeAxis < Δ
    by_cases hp : 0 ≤ p timeAxis
    · rw [max_eq_left hp]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
    · rw [max_eq_right (le_of_not_ge hp)]
      constructor <;> intro hx <;> exfalso <;> linarith [hx.1,hx.2]
  rw [transferMeasure, Measure.map_apply coord_measurable hI, pre]

/-- Every actual phase OS projection vanishes once the non-selected OS
projection vanishes. The comparison uses only equal-register Euclidean
future words and does not assume common Wightman words. -/
theorem nativePhaseBand_zero_of_nonselected {G : Gauge} {L : Register G} {S : Table L}
    {V : Chamber S timeAxis} (P : Spread V) (H : S.Hierarchy)
    (R : P.Resolution) (hR : R.Out) (T : R.X → Table L)
    (he : ∀ i, R.receives (T i) i) (D : ∀ i, Chamber (T i) timeAxis)
    (Δ : ℝ) (hbase : V.flow.ℚmeasure.region (energyBand Δ) = 0) :
    ∀ i, (D i).flow.ℚmeasure.region (energyBand Δ) = 0 := by
  letI := hR.normalized
  letI := hR.support
  have hwords (b : Future L timeAxis) :
      ∀ i, ((D i).flow.ℚmeasure.diagonal ((D i).GNS.plant b)) (energyBand Δ) = 0 := by
    let ν₀ := transferMeasure V.flow (V.GNS.plant b)
    let ν i := transferMeasure (D i).flow ((D i).GNS.plant b)
    have hm (n : ℕ) : Continuous (fun x => ∫ y : I, (y:ℝ)^n ∂ν x) ∧
        (∫ x, ∫ y : I, (y:ℝ)^n ∂ν x ∂R.μ) = ∫ y : I, (y:ℝ)^n ∂ν₀ := by
      obtain ⟨hc,ha⟩ := champ P H n b he hR
      change Continuous (fun i => ∫ y : I, (y:ℝ)^n ∂transferMeasure (D i).flow ((D i).GNS.plant b)) ∧
        (∫ i, ∫ y : I, (y:ℝ)^n ∂transferMeasure (D i).flow ((D i).GNS.plant b) ∂R.μ) =
          ∫ y : I, (y:ℝ)^n ∂transferMeasure V.flow (V.GNS.plant b)
      simp_rw [moment_current]
      refine ⟨Complex.continuous_re.comp hc,?_⟩
      have hi := hc.integrable_of_hasCompactSupport (μ := R.μ) (HasCompactSupport.of_compactSpace _)
      exact (integral_re hi).trans (congrArg Complex.re ha)
    have hn : ν₀ (interval (Real.exp (-(2:ℝ)*Δ)) 1) = 0 := by
      unfold ν₀
      rw [transferMeasure_band_eq, V.flow.ℚmeasure.null_pair (energyBand_m Δ), hbase]
      rfl
    intro i
    simpa only [ν,transferMeasure_band_eq] using
      band_zero_of_moments R.μ ν ν₀ hm (Real.exp (-(2:ℝ)*Δ)) 1 hn i
  intro i
  apply (D i).GNS.by_bud
  intro b
  exact ((D i).flow.ℚmeasure.null_pair (energyBand_m Δ) _).1 (hwords b i)

/-- Actual pinned Wightman endpoint: the phasewise isometric attachment
intertwines Borel projections. No comparison across different Wightman fibers. -/
theorem nativeActorBand_zero_of_nonselected {G : Gauge} {C : Family G} {S : Table C.book}
    {f : Extraction.Order} (F : Spec.Final C f S) (L : Almanac F)
    (Δ : ℝ) (hbase : F.α.room.flow.ℚmeasure.region (energyBand Δ) = 0) :
    ∀ i, (L.actors i).momentum.region (energyBand Δ) = 0 := by
  have hOS := nativePhaseBand_zero_of_nonselected F.α.unselected F.room.kernel
    F.α.space F.phase.phase.decomposition F.α.ensemble F.phase.phase.chosen L.chambers Δ hbase
  intro i
  have hJ : Injective (L.J i) :=
    (⟨(L.J i).toLinearMap,(L.links i).acts.scale⟩ : _ →ₗᵢ[ℂ] _).injective
  ext1 x
  apply hJ
  rw [(L.links i).projections (L.cores i) _ (energyBand_m Δ), hOS i]
  simp

#print axioms nativePhaseBand_zero_of_nonselected
#print axioms nativeActorBand_zero_of_nonselected
end YangMills.PurityGap.NativeOSCutoff
