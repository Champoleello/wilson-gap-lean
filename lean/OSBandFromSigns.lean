import OSCriterion
import SparseScalar
import NativeOSProjection

noncomputable section
namespace YangMills.PurityGap.Packet5.OSBandFromSigns
open MeasureTheory Filter Set YM YM.OS YM.Extraction YM.EveryPhase YM.Next.BOUNDARY
open YMAudit
open YangMills.PurityGap.NativeOSCutoff
open scoped Topology InnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {H : Hilbert}
private theorem moment_heat (T : Semigroup H timeAxis) (x : H) (n : ℕ) :
    YMAudit.SparseScalar.moment (transferMeasure T x) n =
      (inner ℂ x (T.E ((n:ℝ≥0)+(n:ℝ≥0)) x)).re := by
  let t : ℝ≥0 := n
  let P := T.ℚmeasure.diagonal x
  have hc : Continuous transferCoordinate := by unfold transferCoordinate; fun_prop
  have he : YMAudit.SparseScalar.moment (transferMeasure T x) n = ∫ p, boltz (t+t) p ∂P := by
    unfold YMAudit.SparseScalar.moment transferMeasure
    have hc' : Continuous (fun y : YMAudit.SparseScalar.UnitInterval => (y:ℝ)^n) := by fun_prop
    rw [integral_map hc.measurable.aemeasurable hc'.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [T.bright x] with p hp
    change Real.exp (-(2:ℝ) * max (p timeAxis) 0) ^ n =
      Real.exp (-(↑(t+t):ℝ) * p timeAxis)
    rw [max_eq_left hp, ← Real.exp_nat_mul, NNReal.coe_add]
    congr 1
    simp [t]
    ring
  rw [he, boltzmann T x, Complex.ofReal_re]

private theorem openBand_eq (T : Semigroup H timeAxis) (x : H) (Δ : ℝ) :
    transferMeasure T x (YMAudit.SparseScalar.openBand (Real.exp (-(2:ℝ)*Δ))) =
      T.ℚmeasure.diagonal x (energyBand Δ) := by
  let a := Real.exp (-(2:ℝ)*Δ)
  have hc : Continuous transferCoordinate := by unfold transferCoordinate; fun_prop
  have hm : MeasurableSet (YMAudit.SparseScalar.openBand a) :=
    ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)).measurableSet
  have pre : transferCoordinate ⁻¹' YMAudit.SparseScalar.openBand a = energyBand Δ := by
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
  rw [transferMeasure, Measure.map_apply hc.measurable hm, pre]

private theorem energyBand_m (Δ : ℝ) : MeasurableSet (energyBand Δ) :=
  ((isOpen_lt continuous_const Mink.clock_cont).inter (isOpen_lt Mink.clock_cont continuous_const)).measurableSet

variable {G : Gauge} (C : Family G) (S : Table C.book)

/-- Raw table pairing, not an operator or a decay assumption. The physical
stride is two exactly, not t₀: n is the sparse-stencil index. -/
def rawHeat (t : Table.PastTest C.book timeAxis) (n : ℕ) : ℂ :=
  ∫ z, shiftKernel S ((n:ℝ≥0)+(n:ℝ≥0)) t t z ∂volume.prod volume

def rawStencil (t : Table.PastTest C.book timeAxis) (Δ : ℝ) (n : ℕ) : ℂ :=
  let q := Real.exp (-(2:ℝ)*Δ)
  (q:ℂ) * rawHeat C S t n - (1+(q:ℂ))*rawHeat C S t (n+1) + rawHeat C S t (n+2)

/-- Actual OS consumer of the sign, for reuse after ordered thermal assembly. -/
theorem nativeOpenBand_of_rawSigns (Hs : S.Hierarchy) (V : Chamber S timeAxis)
    (Δ : ℝ)
    (signs : ∀ t : Table.PastTest C.book timeAxis, tsupport t.f ⊆ orderedWindow t.n →
      ∃ᶠ n in atTop, 0 ≤ (rawStencil C S t Δ n).re) :
    V.flow.ℚmeasure.region (energyBand Δ) = 0 := by
  apply zero_on_OS_smears V Hs.laws.toSymmetric Hs.smooth
  intro t ht
  let x := smear V t
  let μ := transferMeasure V.flow x
  let q := Real.exp (-(2:ℝ)*Δ)
  have mm (n : ℕ) :
      YMAudit.SparseScalar.moment μ n = (rawHeat C S t n).re := by
    exact (moment_heat V.flow x n).trans (congrArg Complex.re
      (heatGram V Hs.laws.toSymmetric Hs.smooth ((n:ℝ≥0)+(n:ℝ≥0)) t t ht ht))
  have hs : ∃ᶠ n in atTop, 0 ≤ YMAudit.SparseScalar.stencil q (YMAudit.SparseScalar.moment μ) n := by
    apply (signs t ht).mono
    intro n h
    simpa only [YMAudit.SparseScalar.stencil,mm,rawStencil,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      zero_add,zero_mul,sub_zero,q] using h
  have hz := YMAudit.SparseScalar.zero_band_of_frequent_sign μ (Real.exp_pos _).le hs
  have hh : V.flow.ℚmeasure.diagonal x (energyBand Δ) = 0 := by
    simpa only [μ,q,openBand_eq] using hz
  exact (V.flow.ℚmeasure.null_pair (energyBand_m Δ) x).mp hh

#print axioms nativeOpenBand_of_rawSigns
end YangMills.PurityGap.Packet5.OSBandFromSigns
