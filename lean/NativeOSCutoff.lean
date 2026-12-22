import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace YangMills.PurityGap.NativeOSCutoff
open Filter Set MeasureTheory
open scoped unitInterval Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

def read (ν : Measure I) (b : C(I, ℝ)) : ℝ := ∫ x, b x ∂ν

private theorem read_integrable (ν : Measure I) [IsFiniteMeasure ν] (b : C(I, ℝ)) :
    Integrable b ν :=
  (integrable_const ‖b‖).mono' b.continuous.aestronglyMeasurable
    (ae_of_all _ b.norm_coe_le_norm)

private theorem read_error (ν : Measure I) [IsFiniteMeasure ν] (b c : C(I, ℝ)) :
    dist (read ν b) (read ν c) ≤ dist b c * ν.real univ := by
  rw [dist_eq_norm, read, read, ← integral_sub (read_integrable ν b) (read_integrable ν c)]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun x => by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist x

private theorem polynomial_read (μ : Measure X) [IsFiniteMeasure μ] (ν : X → Measure I)
    [∀ x, IsFiniteMeasure (ν x)] (ν₀ : Measure I) [IsFiniteMeasure ν₀]
    (M : ∀ n : ℕ, Continuous (fun x => ∫ y : I, (y:ℝ)^n ∂ν x) ∧
      (∫ x, ∫ y : I, (y:ℝ)^n ∂ν x ∂μ) = ∫ y : I, (y:ℝ)^n ∂ν₀)
    [CompactSpace X]
    (p : Polynomial ℝ) :
    Continuous (fun x => read (ν x) (p.toContinuousMapOn I)) ∧
      (∫ x, read (ν x) (p.toContinuousMapOn I) ∂μ) = read ν₀ (p.toContinuousMapOn I) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd (η : Measure I) [IsFiniteMeasure η] :
        read η ((p+q).toContinuousMapOn I) =
          read η (p.toContinuousMapOn I) + read η (q.toContinuousMapOn I) := by
      unfold read
      rw [← integral_add (read_integrable η _) (read_integrable η _)]
      exact integral_congr_ae (ae_of_all _ (fun x => Polynomial.eval_add))
    simp_rw [hadd]
    refine ⟨hp.1.add hq.1,?_⟩
    rw [integral_add (hp.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hq.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hp.2,hq.2]
  | monomial n a =>
    have Mread (η : Measure I) :
        read η ((Polynomial.monomial n a).toContinuousMapOn I) =
          a * (∫ y : I, (y:ℝ)^n ∂η) := by
      unfold read
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun x => Polynomial.eval_monomial))
    simp_rw [Mread]
    exact ⟨(M n).1.const_mul _, by rw [integral_const_mul, (M n).2]⟩

/-- On the fixed compact transferred-energy coordinate, the exact barycenter
for all continuous tests follows from scalar moments alone. No common Hilbert space. -/
theorem continuous_read_barycenter_of_moments [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (ν : X → Measure I) [∀ x, IsFiniteMeasure (ν x)]
    (ν₀ : Measure I) [IsFiniteMeasure ν₀]
    (M : ∀ n : ℕ, Continuous (fun x => ∫ y : I, (y:ℝ)^n ∂ν x) ∧
      (∫ x, ∫ y : I, (y:ℝ)^n ∂ν x ∂μ) = ∫ y : I, (y:ℝ)^n ∂ν₀)
    (b : C(I, ℝ)) :
    Continuous (fun x => read (ν x) b) ∧ (∫ x, read (ν x) b ∂μ) = read ν₀ b := by
  have C₀ : Continuous fun x => (ν x).real univ := by simpa using (M 0).1
  obtain ⟨K,hK⟩ := (isCompact_range C₀).bddAbove
  let B := max 1 (max K (ν₀.real univ))
  have Bpos : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have bd (x : X) : (ν x).real univ ≤ B :=
    (hK (mem_range_self x)).trans ((le_max_left ..).trans (le_max_right ..))
  have bd₀ : ν₀.real univ ≤ B := (le_max_right ..).trans (le_max_right ..)
  have mem : b ∈ closure (polynomialFunctions (Icc (0:ℝ) 1) : Set (C(I,ℝ))) := by
    change b ∈ (polynomialFunctions (Icc (0:ℝ) 1)).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    simp
  choose q hq hdist using fun n : ℕ =>
    Metric.mem_closure_iff.mp mem (1 / ((n:ℝ)+1)) (by positivity)
  have hpoly n : Continuous (fun x => read (ν x) (q n)) ∧
      (∫ x, read (ν x) (q n) ∂μ) = read ν₀ (q n) := by
    obtain ⟨r, -, hr⟩ := hq n
    rw [← hr]
    exact polynomial_read μ ν ν₀ M r
  let e (n : ℕ) := (1 / ((n:ℝ)+1)) * B
  have he : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).mul_const B
    simpa [e, one_div] using this
  have err (n : ℕ) (x : X) : dist (read (ν x) (q n)) (read (ν x) b) ≤ e n := by
    exact (read_error ..).trans (mul_le_mul (by simpa [dist_comm] using (hdist n).le)
      (bd x) (by positivity) (by positivity))
  have err₀ (n : ℕ) : dist (read ν₀ (q n)) (read ν₀ b) ≤ e n := by
    exact (read_error ..).trans (mul_le_mul (by simpa [dist_comm] using (hdist n).le)
      bd₀ (by positivity) (by positivity))
  have cont : Continuous (fun x => read (ν x) b) := by
    apply continuous_iff_continuousAt.mpr; intro x
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := ((he.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
    filter_upwards [Metric.tendsto_nhds.mp (hpoly n).1.continuousAt (ε/3) (by positivity)] with z hz
    have h₁ := dist_triangle (read (ν z) b) (read (ν z) (q n)) (read (ν x) b)
    have h₂ := dist_triangle (read (ν z) (q n)) (read (ν x) (q n)) (read (ν x) b)
    rw [dist_comm (read (ν z) b) (read (ν z) (q n))] at h₁
    linarith [err n z, err n x]
  refine ⟨cont,?_⟩
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun n : ℕ => ∫ x, read (ν x) (q n) ∂μ)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : ∀ᶠ n in atTop, e n * μ.real univ < ε := (he.mul_const (μ.real univ)).eventually (gt_mem_nhds (show (0:ℝ) * μ.real univ < ε by simpa using hε))
    filter_upwards [ht] with n hn
    rw [dist_eq_norm, ← integral_sub
      ((hpoly n).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
      rw [← dist_eq_norm]; exact err n x)).trans_lt hn
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    rw [(hpoly n).2]
    exact (err₀ n).trans_lt hn

/-- The nonzero set of this single triangular cutoff is exactly the open
interval. Its endpoints are zero. No continuity of sharp band masses. -/
def cutoff (a b : ℝ) : C(I, ℝ) :=
  ⟨fun x => max 0 (min ((x:ℝ)-a) (b-(x:ℝ))), by fun_prop⟩

private theorem cutoff_pos_iff (a b : ℝ) (x : I) :
    0 < cutoff a b x ↔ a < (x:ℝ) ∧ (x:ℝ) < b := by
  change 0 < max 0 (min ((x:ℝ)-a) (b-(x:ℝ))) ↔ _
  rw [lt_max_iff, or_iff_right (lt_irrefl _), lt_min_iff, sub_pos, sub_pos]

def interval (a b : ℝ) : Set I := {x | a < (x:ℝ) ∧ (x:ℝ) < b}

theorem band_zero_of_moments [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (ν : X → Measure I) [∀ x, IsFiniteMeasure (ν x)]
    (ν₀ : Measure I) [IsFiniteMeasure ν₀]
    (M : ∀ n : ℕ, Continuous (fun x => ∫ y : I, (y:ℝ)^n ∂ν x) ∧
      (∫ x, ∫ y : I, (y:ℝ)^n ∂ν x ∂μ) = ∫ y : I, (y:ℝ)^n ∂ν₀)
    (a b : ℝ) (hbase : ν₀ (interval a b) = 0) :
    ∀ x, ν x (interval a b) = 0 := by
  let c := cutoff a b
  have hc : ∀ y, 0 ≤ c y := fun _ => le_max_left ..
  obtain ⟨hcont,havg⟩ := continuous_read_barycenter_of_moments μ ν ν₀ M c
  have hbase' : read ν₀ c = 0 := by
    apply (integral_eq_zero_iff_of_nonneg hc (read_integrable ν₀ c)).mpr
    apply ae_iff.mpr
    apply measure_mono_null _ hbase
    intro x hx
    exact (cutoff_pos_iff ..).mp (lt_of_le_of_ne (hc x) (Ne.symm hx))
  have h₀ : ∀ᵐ x ∂μ, read (ν x) c = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => integral_nonneg hc)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (havg.trans hbase')
  have hall (x : X) : read (ν x) c = 0 := by
    by_contra hn
    have hopen : IsOpen {x | read (ν x) c ≠ 0} :=
      (isClosed_eq hcont continuous_const).isOpen_compl
    exact (hopen.measure_ne_zero _ ⟨x, hn⟩) (ae_iff.mp h₀)
  intro x
  have hae := (integral_eq_zero_iff_of_nonneg hc (read_integrable (ν x) c)).mp (hall x)
  apply measure_mono_null _ (ae_iff.mp hae)
  exact fun y hy hz => (cutoff_pos_iff a b y).2 hy |>.ne' hz

#print axioms continuous_read_barycenter_of_moments
#print axioms band_zero_of_moments
end YangMills.PurityGap.NativeOSCutoff
