import MarkedTaylorFeaturePower

noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace YangMills.PurityGap

theorem markedWilsonTaylorSquareReify {g : GaugeGroup} {L : ℕ} [NeZero L]
    (β : ℝ) (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (N : ℕ) :
    let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
    let s := wilsonFeatureSet g L N
    let J : WilsonSlice g L × WilsonSlice g L → ℂ :=
      fun z => (WilsonTaylorTrunc β haar N z.1 z.2 : ℂ)
    ∃ u v : WilsonFeatureIndex g L × WilsonFeatureIndex g L → Lp ℂ 2 μ,
      ∀ᵐ z ∂μ.prod μ, markedConvolution μ J J z =
        ∑ i ∈ s.product s, u i z.1 * star (v i z.2) := by
  classical
  dsimp only
  let μ : Measure (WilsonSlice g L) := wilsonSpatialHaar haar
  let s := wilsonFeatureSet g L N
  let φ : WilsonFeatureIndex g L → WilsonSlice g L → ℝ :=
    fun i => WilsonTaylorFeature β haar i.1 i.2
  have hm (i) : MemLp (fun x => (φ i x : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (memLp_WilsonTaylorFeature β haar i.1 i.2)
  let f (i) := (hm i).toLp _
  let G (i j) : ℂ := ((∫ x, φ i x * φ j x ∂μ : ℝ) : ℂ)
  let u : WilsonFeatureIndex g L × WilsonFeatureIndex g L → Lp ℂ 2 μ :=
    fun ij => G ij.1 ij.2 • f ij.1
  let v : WilsonFeatureIndex g L × WilsonFeatureIndex g L → Lp ℂ 2 μ :=
    fun ij => f ij.2
  refine ⟨u,v,?_⟩
  have hf (i) : f i =ᵐ[μ] fun x => (φ i x : ℂ) := (hm i).coeFn_toLp
  have hu (ij : WilsonFeatureIndex g L × WilsonFeatureIndex g L) :
      u ij =ᵐ[μ] fun x => G ij.1 ij.2 * (φ ij.1 x : ℂ) := by
    filter_upwards [Lp.coeFn_smul (G ij.1 ij.2) (f ij.1), hf ij.1] with x h₁ h₂
    simp [u, h₁, h₂, smul_eq_mul]
  have hh : ∀ᵐ z ∂μ.prod μ, ∀ ij ∈ s.product s,
      u ij z.1 = G ij.1 ij.2 * (φ ij.1 z.1 : ℂ) ∧
      v ij z.2 = (φ ij.2 z.2 : ℂ) :=
    (ae_ball_iff (s.product s).countable_toSet).2 fun ij _ =>
      (Measure.quasiMeasurePreserving_fst.ae (hu ij)).and
        (Measure.quasiMeasurePreserving_snd.ae (hf ij.2))
  filter_upwards [hh] with z hz
  rw [wilsonTaylorSquareFeatures β hβ haar N]
  refine Eq.trans ?_ ((Finset.sum_product s s (fun i => u i z.1 * star (v i z.2))).symm)
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hhij := hz (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
  rw [hhij.1, hhij.2]
  change (φ i z.1 : ℂ) * G i j * (φ j z.2 : ℂ) =
    G i j * (φ i z.1 : ℂ) * star (φ j z.2 : ℂ)
  have hs : star (φ j z.2 : ℂ) = (φ j z.2 : ℂ) := Complex.conj_ofReal _
  rw [hs, mul_comm (φ i z.1 : ℂ) (G i j)]

#print axioms markedWilsonTaylorSquareReify
end YangMills.PurityGap
