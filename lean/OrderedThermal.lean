import YM.Extraction.Orders
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace YangMills.PurityGap.Packet5.OrderedThermal
open Filter Set
open scoped Topology
open YM.Extraction

theorem limits_map₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Order} {A B : ℕ → Prop} {U : ℕ → ℕ → X} {W : ℕ → ℕ → Y} {a : X} {b : Y}
    (J : X × Y → Z) (hJ : Continuous J)
    (hu : f.limits A U a) (hw : f.limits B W b) :
    f.limits (fun p => A p ∧ B p) (fun N p => J (U N p,W N p)) (J (a,b)) := by
  obtain ⟨hA,u,hu,hu'⟩ := hu
  obtain ⟨hB,w,hw,hw'⟩ := hw
  exact ⟨hA.and hB, fun p => J (u p,w p), fun p hp =>
    (hJ.tendsto _).comp ((hu p hp.1).prodMk_nhds (hw p hp.2)),
    (hJ.tendsto _).comp (hu'.prodMk_nhds hw')⟩

theorem limits_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Order} {A : ℕ → Prop} {U : ℕ → ℕ → X} {a : X}
    (J : X → Y) (hJ : Continuous J) (hu : f.limits A U a) :
    f.limits A (fun N p => J (U N p)) (J a) := by
  obtain ⟨hA,u,hu,hu'⟩ := hu
  exact ⟨hA,fun p => J (u p),fun p hp => (hJ.tendsto _).comp (hu p hp),
    (hJ.tendsto _).comp hu'⟩

def variance (m g : ℂ) : ℝ := g.re - ‖m‖^2

theorem variance_limits {f : Order} {A B : ℕ → Prop} {m g : ℕ → ℕ → ℂ}
    {mLim gLim : ℂ} (hm : f.limits A m mLim) (hg : f.limits B g gLim) :
    f.limits (fun p => A p ∧ B p) (fun N p => variance (m N p) (g N p))
      (variance mLim gLim) :=
  limits_map₂ (fun x => variance x.1 x.2)
    ((Complex.continuous_re.comp continuous_snd).sub (continuous_fst.norm.pow 2)) hm hg

def thermalFactor (Δ V : ℝ) : ℝ := Real.exp (-Δ*V/2)/64

/-- This is a genuine two-stage limit of the actual same-mark residual.
Its inner value can be nonzero at each fixed period. -/
theorem residual_limits {f : Order} {A : ℕ → Prop} {var : ℕ → ℕ → ℝ} {vLim : ℝ}
    (hv : f.limits A var vLim) (V : ℕ → ℝ) (hV : Tendsto V atTop atTop)
    {Δ : ℝ} (hd : 0 < Δ) :
    f.limits A (fun N p => thermalFactor Δ (V p) * Real.sqrt (var N p)) 0 := by
  obtain ⟨hA,v,hv,hv'⟩ := hv
  refine ⟨hA,fun p => thermalFactor Δ (V p) * Real.sqrt (v p),
    fun p hp => ((Real.continuous_sqrt.tendsto _).comp (hv p hp)).const_mul _,?_⟩
  have he : Tendsto (fun p => thermalFactor Δ (V (f.per p))) atTop (𝓝 0) := by
    have H := (Real.tendsto_exp_atBot.comp
      ((hV.comp f.per.cofinal).const_mul_atTop_of_neg (show -Δ/2 < 0 by linarith))).div_const 64
    simp only [zero_div] at H
    exact H.congr (fun p => by simp [thermalFactor]; ring_nf)
  simpa only [zero_mul, Function.comp_apply] using he.mul ((Real.continuous_sqrt.tendsto _).comp hv')

/-- Common late bound for each fixed mark; the bound is not uniform when the
test, and hence its fourth-degree read, changes with n. -/
theorem variance_late_bounded {f : Order} {A B : ℕ → Prop} {m g : ℕ → ℕ → ℂ}
    {mLim gLim : ℂ} (hm : f.limits A m mLim) (hg : f.limits B g gLim) :
    f.late (fun N p => variance (m N p) (g N p) ≤ variance mLim gLim + 1) := by
  exact (Order.neighborhood (variance_limits hm hg)
    (gt_mem_nhds (show variance mLim gLim < variance mLim gLim+1 by linarith))).mono
       (fun _ hp => hp.mono fun _ h => le_of_lt h)

/-- Remove the variance/thermal residual without any interchange of limits. -/
theorem mean_nonneg_of_marked_budget {f : Order} {A B : ℕ → Prop} {m g : ℕ → ℕ → ℂ}
    {mLim gLim : ℂ} (hm : f.limits A m mLim) (hg : f.limits B g gLim)
    (V : ℕ → ℝ) (hV : Tendsto V atTop atTop) {Δ : ℝ} (hd : 0 < Δ)
    (hbound : f.late (fun N p =>
      0 ≤ (m N p).re + thermalFactor Δ (V p) * Real.sqrt (variance (m N p) (g N p)))) :
    0 ≤ mLim.re := by
  have hres := residual_limits (variance_limits hm hg) V hV hd
  have ht := limits_map₂ (fun z : ℂ × ℝ => z.1.re+z.2)
    ((Complex.continuous_re.comp continuous_fst).add continuous_snd) hm hres
  by_contra! h
  have hf := Order.neighborhood ht (s := Iio 0) (Iio_mem_nhds (show mLim.re + 0 < 0 by simpa using h))
  have hout := hf.and hbound
  obtain ⟨p,hp⟩ := hout.exists
  obtain ⟨N,hN⟩ := (hp.1.and hp.2).exists
  exact (not_lt_of_ge hN.2) hN.1

theorem thermalFactor_sq (Δ V : ℝ) :
    thermalFactor Δ V ^ 2 = Real.exp (-Δ*V) / 4096 := by
  unfold thermalFactor
  rw [div_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2 <;> ring

/-- Produces the sign inequality from the norm-squared budget and the sign
of the vacuum element of exactly the same marked operator. -/
theorem thermal_sign {m g c : ℂ} {Δ V : ℝ}
    (hv : 0 ≤ variance m g) (hc : 0 ≤ c.re)
    (h : ‖m-c‖^2 ≤ (Real.exp (-Δ*V)/4096) * variance m g) :
    0 ≤ m.re + thermalFactor Δ V * Real.sqrt (variance m g) := by
  have ht : 0 ≤ thermalFactor Δ V := by unfold thermalFactor; positivity
  have hh : ‖m-c‖ ≤ thermalFactor Δ V * Real.sqrt (variance m g) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))).mp
    rwa [mul_pow, thermalFactor_sq, Real.sq_sqrt hv]
  have hr : -(m-c).re ≤ ‖m-c‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hr
  linarith
#print axioms variance_limits
#print axioms residual_limits
#print axioms variance_late_bounded
#print axioms mean_nonneg_of_marked_budget
#print axioms thermal_sign
end YangMills.PurityGap.Packet5.OrderedThermal
