import OrderedOS
import HeatGram
import SmearedOS
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
-- Private integration candidate. Code below this header is an excerpt of the
-- project supplement (see docs/PROVENANCE-SOURCE.md); no pin sources vendored.
set_option autoImplicit false
noncomputable section
namespace YMAudit
open YM
open EveryPhase Boundary OS Org Word Table Table.Pairing Next.BOUNDARY Spec Spectral
open Set Filter MeasureTheory Function
open scoped Topology InnerProductSpace NNReal ContDiff ComplexConjugate
variable {G : Gauge} {R : Register G} {T : Table R} (V : Chamber T timeAxis)

theorem zero_on_OS_smears (hs : T.Symmetric) (ht : T.Smooth) (Q : V.H.Op)
    (test : ∀ t : PastTest R timeAxis, tsupport t.f ⊆ orderedWindow t.n → Q (smear V t) = 0) : Q = 0 := by
  apply ContinuousLinearMap.ext_on (dense_ordered_point_vectors V hs ht)
  rintro z ⟨n,x,v,hp,ho,rfl⟩
  let f := plantOn V v
  let W := orderedWindow n
  have hw := orderedWindow_open n
  have hf : ContinuousOn f W := plantOn_continuous V hs ht v
  have hQ : ContinuousOn (fun x => Q (f x)) W := Q.continuous.comp_continuousOn hf
  have hnull (g : Points n → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (hgW : tsupport g ⊆ W) : (∫ y, g y • Q (f y)) = 0 := by
    let gc : Points n → ℂ := Complex.ofRealCLM ∘ g
    have he : tsupport gc = tsupport g := by
      unfold tsupport
      rw [show support gc = support g by ext; simp [gc]]
    let t : PastTest R timeAxis :=
      ⟨n,v,⟨gc,Complex.ofRealCLM.contDiff.comp hg, (by change IsCompact (tsupport gc); rw [he]; exact hc),
        fun y hy => (hgW (he ▸ hy)).1.1⟩, fun y hy => (hgW (he ▸ hy)).1.2⟩
    have hit := test t (he.symm ▸ hgW)
    have hcont : Continuous (fun y => g y • f y) := by
      apply continuous_iff_continuousAt.mpr; intro y
      by_cases hy : y ∈ W
      · exact hg.continuous.continuousAt.smul ((hf y hy).continuousAt (hw.mem_nhds hy))
      have hN : ∀ᶠ z in 𝓝 y, z ∉ tsupport g := (isClosed_tsupport g).isOpen_compl.mem_nhds (show y ∈ (tsupport g)ᶜ from fun h => hy (hgW h))
      apply (show ContinuousAt (fun _ : Points n => (0 : V.H)) y from continuousAt_const).congr
      filter_upwards [hN] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    have hInt : Integrable (fun y => g y • f y) := hcont.integrable_of_hasCompactSupport hc.smul_right
    have hh := (Q.restrictScalars ℝ).integral_comp_comm hInt
    change Q (∫ y, t.f y • f y) = 0 at hit
    have hsm (y) : t.f y • f y = g y • f y := by
      change ((g y : ℝ) : ℂ) • f y = g y • f y
      exact Complex.coe_smul _ _
    simp_rw [hsm] at hit
    calc
      _ = ∫ y, (Q.restrictScalars ℝ) (g y • f y) := by
        apply integral_congr_ae; filter_upwards with y
        exact ((Q.restrictScalars ℝ).map_smul (g y) (f y)).symm
      _ = _ := hh.trans hit
  have he := hw.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hQ.locallyIntegrableOn hw.measurableSet) hnull
  have hp0 := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hw.measurableSet).mpr he) hw hQ continuousOn_const
  change Q _ = (0 : V.H)
  simpa only [f,plantOn,dif_pos hp] using hp0 (show x ∈ W from ⟨hp,ho⟩)

end YMAudit
