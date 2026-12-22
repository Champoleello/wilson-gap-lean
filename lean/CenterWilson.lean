import CenterLoss
import PurityGapWilsonOperatorRepV4
import PurityGapWilsonCycleReindexV2
import GibbsWilson

/-! Exact Wilson input to the four-cut estimate. The zero-cost relation
is gauge equivalence of the spatial slices. The representation is unitary,
and the Haar normalizations and transition kernel are the ones in P1. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory Set TopologicalSpace Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem coord_norm (g : GaugeGroup) (u : g.image) :
    (∑ k : GaugeCoord g, gaugeCoord g u k * gaugeCoord g u k) = ((g.n+1:ℕ):ℝ) := by
  rw [← public_trace_dot,mul_inv_cancel]
  simp [Matrix.trace_one]

theorem zero_pair (g : GaugeGroup) (A B : g.image)
    (h : pubDefect g (A * B⁻¹) = 0) : A = B := by
  have hd : (A * B⁻¹).val.val.trace.re = ((g.n+1:ℕ):ℝ) := by
    have hh : (A * B⁻¹).val.val.trace.re / ((g.n+1:ℕ):ℝ) = 1 :=
      (sub_eq_zero.mp h).symm
    rw [div_eq_iff (by positivity),one_mul] at hh
    exact hh
  have hs : ∑ k : GaugeCoord g, (gaugeCoord g A k - gaugeCoord g B k)^2 = 0 := by
    calc
      _ = ∑ k : GaugeCoord g, (gaugeCoord g A k * gaugeCoord g A k +
          gaugeCoord g B k * gaugeCoord g B k - 2*(gaugeCoord g A k * gaugeCoord g B k)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          coord_norm,coord_norm,← public_trace_dot,hd]
        ring
  have he (k : GaugeCoord g) : gaugeCoord g A k = gaugeCoord g B k :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs k (Finset.mem_univ _)))
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · simpa [gaugeCoord] using he ((i,j),false)
  · simpa [gaugeCoord] using he ((i,j),true)

variable {L : ℕ} [NeZero L]

def fullCost (A B : Slice g.image L) (H : Spatial L → g.image) :=
  (sliceEnergy (g := g) A + sliceEnergy (g := g) B)/2 + ribbonEnergy (g := g) A B H

theorem cost_cont (g : GaugeGroup) (L : ℕ) [NeZero L] :
    Continuous (fun p : (Slice g.image L × Slice g.image L) × (Spatial L → g.image) =>
      fullCost (g := g) p.1.1 p.1.2 p.2) :=
  ((((continuous_sliceEnergy g L).comp continuous_fst.fst).add
     ((continuous_sliceEnergy g L).comp continuous_fst.snd)).div_const 2).add
       (continuous_ribbonEnergy g L)

theorem ribbon_nonneg (A B : Slice g.image L) (H : Spatial L → g.image) :
    0 ≤ ribbonEnergy (g := g) A B H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pubDefect_nonneg g _

theorem cost_nonneg (A B : Slice g.image L) (H : Spatial L → g.image) :
    0 ≤ fullCost (g := g) A B H :=
  add_nonneg (div_nonneg (add_nonneg (sliceEnergy_nonneg A) (sliceEnergy_nonneg B))
    (by norm_num)) (ribbon_nonneg A B H)

theorem cost_zero (A B : Slice g.image L) (H : Spatial L → g.image)
    (h : fullCost (g := g) A B H = 0) : orbit A B := by
  have hr : ribbonEnergy (g := g) A B H = 0 := by
    unfold fullCost at h
    linarith only [h, sliceEnergy_nonneg (g := g) A, sliceEnergy_nonneg (g := g) B,
      ribbon_nonneg (g := g) A B H]
  let d (x : Spatial L) (i : Fin 3) := pubDefect g (A (x,i) *
    (H x * B (x,i) * (H (x+Pi.single i 1))⁻¹)⁻¹)
  have hn (x : Spatial L) (i : Fin 3) : 0 ≤ d x i := pubDefect_nonneg g _
  change ∑ x, ∑ i, d x i = 0 at hr
  refine ⟨H,fun x i => zero_pair g _ _ ?_⟩
  have hx : ∑ j, d x j = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun j _ => hn u j)).mp hr x (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn x j)).mp hx i (Finset.mem_univ _)

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

def positiveKernel (L : ℕ) [NeZero L] (β : ℝ) : Kernel (Slice g.image L) :=
  publicWilsonKernel (g := g) (max β 0) μ

theorem cont_at_pair {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X → X → Y → ℝ)
    (h : Continuous (fun p : (X × X) × Y => e p.1.1 p.1.2 p.2)) (x y : X) (b : ℝ) :
    Continuous (fun z => Real.exp (-b*e x y z)) := by
  have hc : Continuous (e x y) :=
    h.comp ((continuous_const (y := (x,y))).prodMk continuous_id)
  exact Real.continuous_exp.comp (hc.const_mul (-b))

def wilsonBarrier (L : ℕ) [NeZero L] :
    Barrier orbit (positiveKernel μ L) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L) := Finite.to_countable
  letI : OpensMeasurableSpace (Spatial L → g.image) := Pi.opensMeasurableSpace
  apply integrated (Measure.pi (fun _ : Spatial L => μ)) (fullCost (g := g) (L := L))
    (fun β => balancedRibbonWeight (g := g) (max β 0))
  · exact cost_cont g L
  · exact cost_nonneg
  · exact cost_zero
  · intro β x y
    exact cont_at_pair (fullCost (g := g)) (cost_cont g L) x y (max β 0)
  · exact fun _ _ _ _ _ => (Real.exp_pos _).le
  · intro β h x y z
    rw [max_eq_left h]; exact le_rfl

variable [μ.IsMulLeftInvariant]

theorem wilson_cont (L : ℕ) [NeZero L] (β : ℝ) : Regular (positiveKernel μ L β) :=
  continuous_publicWilsonKernel_joint (L := L) (max β 0) (le_max_right _ _) μ

theorem wilson_symm (β : ℝ) (A B : Slice g.image L) :
    positiveKernel μ L β A B = positiveKernel μ L β B A := by
  have ht := WilsonTaylorTrunc_uniform_tendsto (L := L) (max β 0) (le_max_right _ _) μ
  have h (n : ℕ) : WilsonTaylorTrunc (max β 0) μ n A B = WilsonTaylorTrunc (max β 0) μ n B A := by
    rw [WilsonTaylorTrunc_features _ (le_max_right _ _),WilsonTaylorTrunc_features _ (le_max_right _ _)]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact tendsto_nhds_unique_of_eventuallyEq (ht.tendsto_at (A,B)) (ht.tendsto_at (B,A))
    (Eventually.of_forall h)

#print axioms zero_pair
#print axioms cost_zero
#print axioms wilsonBarrier
#print axioms wilson_symm
end YangMills.PurityGap.Center
