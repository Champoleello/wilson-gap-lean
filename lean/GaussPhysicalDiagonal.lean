import MarkedGauge

noncomputable section
namespace YangMills.PurityGap.Packet4.PhysicalDiagonal

open MeasureTheory Filter MarkedGauge
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

section Abstract
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [CompleteSpace V]

def compress (A : E →L[ℂ] E) : V →L[ℂ] V :=
  V.orthogonalProjectionOnto.comp (A.comp V.subtypeL)

omit [CompleteSpace E] in
private theorem projectedInner (u : V) (x : E) :
    ⟪u, V.orthogonalProjectionOnto x⟫_ℂ = ⟪(u : E), x⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem adapted (b : HilbertBasis ι ℂ V) :
    ∃ (w : Set E) (e : HilbertBasis w ℂ E) (f : ι ↪ w),
      (∀ i, e (f i) = (b i : E)) ∧ ∀ j, j ∉ Set.range f → e j ∈ Vᗮ := by
  let c : ι → E := fun i => (b i : E)
  have hc : Orthonormal ℂ c := by
    classical
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp b.orthonormal
  have hci : Function.Injective c := by
    classical
    intro i j h
    by_contra hn
    have hp := orthonormal_iff_ite.mp hc i j
    rw [if_neg hn, h, orthonormal_iff_ite.mp hc j j, if_pos rfl] at hp
    exact one_ne_zero hp
  have hc' : Orthonormal ℂ ((↑) : Set.range c → E) := by
    classical
    let en := Equiv.ofInjective c hci
    have hh := hc.comp en.symm en.symm.injective
    have he : c ∘ en.symm = ((↑) : Set.range c → E) := by
      funext j
      exact congrArg (fun z : Set.range c => z.val) (en.apply_symm_apply j)
    exact he ▸ hh
  obtain ⟨w,e,hw,he⟩ := hc'.exists_hilbertBasis_extension
  let f : ι ↪ w := ⟨fun i => ⟨c i,hw (Set.mem_range_self i)⟩,
    fun _ _ h => hci (congrArg (fun z : w => z.val) h)⟩
  have hf (i) : e (f i) = (b i : E) := congrFun he (f i)
  refine ⟨w,e,f,hf,?_⟩
  intro j hj
  have hi (i : ι) : ⟪(b i : E), e j⟫_ℂ = 0 := by
    classical
    rw [← hf]
    exact (orthonormal_iff_ite.mp e.orthonormal (f i) j).trans (if_neg (fun h => hj ⟨i,h⟩))
  have hz : V.orthogonalProjectionOnto (e j) = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, projectedInner, hi, map_zero]
    rfl
  apply (V.starProjection_apply_eq_zero_iff).mp
  simp [Submodule.starProjection_apply,hz]

theorem compressionDiagonal (b : HilbertBasis ι ℂ V) {κ : Type*} (e : HilbertBasis κ ℂ E)
    (f : ι ↪ κ) (hf : ∀ i, e (f i) = (b i : E))
    (horth : ∀ j, j ∉ Set.range f → e j ∈ Vᗮ)
    (A B : E →L[ℂ] E)
    (hB : (V.starProjection.comp B).comp V.starProjection = B)
    (hs : Summable (fun j => ‖⟪e j, A (B (e j))⟫_ℂ‖)) :
    Summable (fun i => ‖⟪b i, compress V A (compress V B (b i))⟫_ℂ‖) ∧
    (∑' j, ⟪e j, A (B (e j))⟫_ℂ) =
    (∑' i, ⟪b i, compress V A (compress V B (b i))⟫_ℂ) := by
  have hb (x : V) : V.starProjection (B x) = B x := by
    have he := DFunLike.congr_fun hB (x : E)
    simpa [ContinuousLinearMap.comp_apply] using he
  let d := fun j => ⟪e j, A (B (e j))⟫_ℂ
  have h (i) : d (f i) = ⟪b i, compress V A (compress V B (b i))⟫_ℂ := by
    dsimp only [d]
    rw [hf]
    change _ = ⟪b i, V.orthogonalProjectionOnto (A (V.starProjection (B (b i : E))))⟫_ℂ
    rw [hb,projectedInner]
  have hzero (j) (hj : j ∉ Set.range f) : d j = 0 := by
    have he := (V.starProjection_apply_eq_zero_iff).mpr (horth j hj)
    have hz : B (e j) = 0 := by
      rw [← DFunLike.congr_fun hB (e j)]
      simp [ContinuousLinearMap.comp_apply,he]
    simp [d,hz]
  refine ⟨?_,?_⟩
  · simp_rw [← h]
    exact hs.comp_injective f.injective
  · simp_rw [← h]
    classical
    let en : ι ≃ Set.range f := Equiv.ofInjective f f.injective
    change (∑' j, d j) = ∑' i, d (f i)
    have heu : (∑' z : Set.range f, d z) = ∑' i, d (f i) :=
      (en.tsum_eq (fun z : Set.range f => d z)).symm
    rw [← heu,tsum_subtype]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ Set.range f
    · simp [Set.indicator_of_mem hj]
    · simp [Set.indicator_of_notMem hj,hzero j hj]

/-- Restriction is unital on maps preserving V, including every power zero. -/
theorem compress_pow_apply (T : E →L[ℂ] E) (ht : ∀ x : V, T x ∈ V) (q : ℕ) (u : V) :
    ((compress V T ^ q) u : E) = (T ^ q) (u : E) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ',pow_succ']
    change V.starProjection (T ((compress V T ^ q) u : E)) = T ((T ^ q) (u : E))
    rw [← ih]
    exact V.starProjection_eq_self_iff.mpr (ht _)

theorem word_on_physical (F T H : E →L[ℂ] E)
    (hf : ∀ x : V, F x ∈ V) (ht : ∀ x : V, T x ∈ V) (hh : ∀ x : V, H x ∈ V)
    (k r : ℕ) (u : V) :
    ((compress V F * compress V T ^ k * compress V H * compress V T ^ r) u : E) =
      (F * T ^ k * H * T ^ r) (u : E) := by
  have simpA (A : E →L[ℂ] E) (hA : ∀ x : V, A x ∈ V) (v : V) :
      (compress V A v : E) = A v := V.starProjection_eq_self_iff.mpr (hA v)
  simp only [mul_apply_eq_comp, simpA F hf, simpA H hh, compress_pow_apply V T ht]

end Abstract

#print axioms adapted
#print axioms compressionDiagonal
#print axioms word_on_physical


section Public
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

local notation "μ" => wilsonSpatialHaar (L := L) haar

abbrev gaugeSector : Submodule ℂ (Lp ℂ 2 μ) :=
  fixedC μ temporalTranslate (measurePreserving_wilsonGauge haar)

def cleanKernel (β : ℝ) (z : WilsonSlice g L × WilsonSlice g L) : ℂ :=
  publicWilsonKernel β haar z.1 z.2
def cleanTransfer (β : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  cutRowOperator μ (cleanKernel haar β)
def physicalTransferC (β : ℝ) : gaugeSector (L := L) haar →L[ℂ] gaugeSector (L := L) haar :=
  compress (gaugeSector haar) (cleanTransfer haar β)

variable (β : ℝ) (hβ : 0 ≤ β)

include hβ in
theorem clean_rep (f : Lp ℂ 2 μ) :
    (fun x => (cleanTransfer haar β f) x) =ᵐ[μ] markedComplexRow μ (cleanKernel haar β) f := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  have hJ : Continuous (cleanKernel (L := L) haar β) :=
    Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint (L := L) β hβ haar)
  obtain ⟨c,hc,hb⟩ := markedCompactNormBound _ hJ
  unfold cleanTransfer
  rw [cutRowOperator_unique μ _ _ (markedComplexKernelOp_rep μ _ hJ.measurable c hc hb)]
  exact markedComplexKernelOp_rep μ _ hJ.measurable c hc hb f

include hβ in
theorem cleanSquare :
    cutRowOperator μ (markedConvolution μ (cleanKernel haar β) (cleanKernel haar β)) =
      (cleanTransfer haar β : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)^2 := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let J := cleanKernel (L := L) haar β
  have hJ : Continuous J := Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint (L := L) β hβ haar)
  obtain ⟨c,hc,hb⟩ := markedCompactNormBound J hJ
  let A := markedComplexKernelOp μ J hJ.measurable c hc hb
  have eA : cleanTransfer haar β = A := cutRowOperator_unique μ J A (markedComplexKernelOp_rep μ J hJ.measurable c hc hb)
  rw [eA,pow_two]
  apply cutRowOperator_unique
  intro f
  change (fun x => (A (A f)) x) =ᵐ[μ] _
  rw [markedKernelComposition_actual μ J J hJ.measurable hJ.measurable c c hc hc hb hb f]
  exact markedComplexKernelOp_rep μ _ _ _ _ _ f

include hβ in
theorem clean_PRP :
    let V := gaugeSector (L := L) haar
    let T := cleanTransfer (L := L) haar β
    (V.starProjection.comp T).comp V.starProjection = T := by
  dsimp only
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  have hJ : Continuous (cleanKernel (L := L) haar β) :=
    Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint (L := L) β hβ haar)
  obtain ⟨c,hc,hb⟩ := markedCompactNormBound _ hJ
  apply row_PRP μ _ (measurePreserving_wilsonGauge haar) _ hJ.measurable c hc hb
  · intro j x y; simp [cleanKernel, publicWilsonKernel_gauge_left]
  · intro j x y; simp [cleanKernel, publicWilsonKernel_gauge_right]

def embedR (f : WilsonHilbert g L haar) : Lp ℂ 2 μ := Complex.ofRealCLM.compLp f

include hβ in
theorem real_intertwine (f : WilsonHilbert g L haar) :
    cleanTransfer haar β (embedR haar f) = embedR haar (wilsonTransferOp β hβ haar f) := by
  apply Lp.ext
  filter_upwards [clean_rep haar β hβ (embedR haar f),
    Complex.ofRealCLM.coeFn_compLp (wilsonTransferOp β hβ haar f),wilsonTransferOp_rep β hβ haar f] with x hx hy hz
  change (cleanTransfer haar β (embedR haar f)) x = (Complex.ofRealCLM.compLp (wilsonTransferOp β hβ haar f)) x
  rw [hx,hy]
  change markedComplexRow μ (cleanKernel haar β) (embedR haar f) x = ((wilsonTransferOp β hβ haar f) x : ℂ)
  rw [hz,← integral_complex_ofReal]
  unfold markedComplexRow
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with y he
  change ↑(publicWilsonKernel β haar x y) * (Complex.ofRealCLM.compLp f) y =
    ((publicWilsonKernel β haar x y * f y : ℝ) : ℂ)
  rw [he]
  exact (Complex.ofReal_mul _ _).symm

theorem embedR_fixed (f : wilsonGaussSubspace (L := L) haar) :
    embedR haar f.val ∈ gaugeSector (L := L) haar := by
  rw [fixed_iff]
  intro j
  apply Lp.ext
  let h := measurePreserving_wilsonGauge haar j
  have hr := (mem_wilsonGaussSubspace_iff haar f.val).mp f.prop j
  have hh := Lp.coeFn_compMeasurePreserving f.val h
  have hp := Lp.coeFn_compMeasurePreserving (embedR haar f.val) h
  have he := Complex.ofRealCLM.coeFn_compLp f.val
  filter_upwards [hh,hp,he,h.quasiMeasurePreserving.ae_eq_comp he] with x hx hy hz hw
  change (wilsonGaugePullback haar j f.val) x = f.val (temporalTranslate j x) at hx
  change (pullC μ temporalTranslate _ j (embedR haar f.val)) x =
    (embedR haar f.val) (temporalTranslate j x) at hy
  rw [hr] at hx
  change (embedR haar f.val) (temporalTranslate j x) = Complex.ofRealCLM (f.val (temporalTranslate j x)) at hw
  change (embedR haar f.val) x = Complex.ofRealCLM (f.val x) at hz
  rw [hy,hw,hz,hx]

def embedPhysical (f : wilsonGaussSubspace (L := L) haar) : gaugeSector (L := L) haar :=
  ⟨embedR haar f.val,embedR_fixed haar f⟩

theorem physical_real_intertwine (f : wilsonGaussSubspace (L := L) haar) :
    physicalTransferC haar β (embedPhysical haar f) =
      embedPhysical haar (wilsonPhysicalTransfer haar β hβ f) := by
  apply Subtype.ext
  change (gaugeSector haar).starProjection (cleanTransfer haar β (embedR haar f.val)) =
    embedR haar (wilsonTransferOp β hβ haar f.val)
  rw [real_intertwine haar β hβ, Submodule.starProjection_eq_self_iff]
  exact embedR_fixed haar (wilsonPhysicalTransfer haar β hβ f)

end Public

#print axioms cleanSquare
#print axioms clean_PRP
#print axioms physical_real_intertwine

section PublicTrace
variable {g : GaugeGroup} {L : ℕ} [NeZero L] {ι κ : Type*}
    (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
local notation "μ" => wilsonSpatialHaar (L := L) haar
local notation "V" => gaugeSector (L := L) haar

theorem realParts_fixed (D : ℂ →L[ℝ] ℝ) (u : V) :
    D.compLp u.val ∈ wilsonGaussSubspace (L := L) haar := by
  rw [mem_wilsonGaussSubspace_iff]
  intro j
  apply Lp.ext
  let h := measurePreserving_wilsonGauge haar j
  have hh := Lp.coeFn_compMeasurePreserving (D.compLp u.val) h
  have hp := Lp.coeFn_compMeasurePreserving u.val h
  have he := D.coeFn_compLp u.val
  have hf := (fixed_iff μ temporalTranslate (measurePreserving_wilsonGauge haar) u.val).mp u.prop j
  filter_upwards [hh,hp,he,h.quasiMeasurePreserving.ae_eq_comp he] with x hx hy hz hw
  change (wilsonGaugePullback haar j (D.compLp u.val)) x = (D.compLp u.val) (temporalTranslate j x) at hx
  change (pullC μ temporalTranslate _ j u.val) x = u.val (temporalTranslate j x) at hy
  rw [hf] at hy
  change (D.compLp u.val) (temporalTranslate j x) = D (u.val (temporalTranslate j x)) at hw
  rw [hx,hw,hz,hy]

/-- Every physical complex vector has real and imaginary parts in the very
real physical sector of the prior packet, rather than in a new real transfer. -/
theorem physical_re_im (u : V) :
    ∃ (r i : wilsonGaussSubspace (L := L) haar),
      u = embedPhysical haar r + Complex.I • embedPhysical haar i := by
  let r := Complex.reCLM.compLp u.val
  let i := Complex.imCLM.compLp u.val
  refine ⟨⟨r,realParts_fixed haar _ u⟩,⟨i,realParts_fixed haar _ u⟩,?_⟩
  apply Subtype.ext
  change u.val = embedR haar r + Complex.I • embedR haar i
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (embedR haar r) (Complex.I • embedR haar i),
    Lp.coeFn_smul Complex.I (embedR haar i),Complex.ofRealCLM.coeFn_compLp r,Complex.ofRealCLM.coeFn_compLp i,
    Complex.reCLM.coeFn_compLp u.val,Complex.imCLM.coeFn_compLp u.val] with x ha hs hr hi hrr hii
  rw [ha]
  simp only [Pi.add_apply,hs,Pi.smul_apply]
  change u.val x = (Complex.ofRealCLM.compLp r) x + Complex.I * (Complex.ofRealCLM.compLp i) x
  rw [hr,hi]
  change u.val x = (r x : ℂ) + Complex.I * (i x : ℂ)
  rw [show r x = (u.val x).re from hrr,show i x = (u.val x).im from hii,mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

theorem supported_of_PRP (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hB : ((V).starProjection.comp B).comp (V).starProjection = B) :
    (∀ x, B x ∈ V) ∧ (∀ x ∈ Vᗮ, B x = 0) := by
  constructor
  · intro x
    rw [← DFunLike.congr_fun hB x]
    exact ((V).orthogonalProjectionOnto (B ((V).starProjection x))).prop
  · intro x hx
    rw [← DFunLike.congr_fun hB x]
    simp [ContinuousLinearMap.comp_apply, (V).starProjection_apply_eq_zero_iff.mpr hx]

theorem cut_diagonal_physical (β : ℝ) (hβ : 0 ≤ β)
    (b : HilbertBasis ι ℂ V) (e : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (f : ι ↪ κ)
    (hbe : ∀ i, e (f i) = (b i : Lp ℂ 2 μ)) (horth : ∀ j, j ∉ Set.range f → e j ∈ Vᗮ)
    (R : WilsonSlice g L × WilsonSlice g L → ℂ) (hR : Continuous R) :
    let A := cutRowOperator μ R
    let B := cutRowOperator μ (markedConvolution μ (cleanKernel haar β) (cleanKernel haar β))
    let Tg := physicalTransferC (L := L) haar β
    Summable (fun i => ‖⟪b i, compress V A ((Tg ^ 2) (b i))⟫_ℂ‖) ∧
    (∑' j, ⟪e j, A (B (e j))⟫_ℂ) =
    (∑' i, ⟪b i, compress V A ((Tg ^ 2) (b i))⟫_ℂ) := by
  dsimp only
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g L) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial L × Fin 3 => haar))
  let J := cleanKernel (L := L) haar β
  let Q := markedConvolution μ J J
  let T := cleanTransfer (L := L) haar β
  let B := cutRowOperator μ Q
  let A := cutRowOperator μ R
  have hJ : Continuous J := Complex.continuous_ofReal.comp (continuous_publicWilsonKernel_joint (L := L) β hβ haar)
  obtain ⟨c,hc,hRc⟩ := markedCompactNormBound R hR
  obtain ⟨d,hd,hJd⟩ := markedCompactNormBound J hJ
  let hQ := markedConvolutionMeasurable μ J J hJ.measurable hJ.measurable
  let hQd := markedConvolutionBound μ J J d d hd hd hJd hJd
  have eA := cutRowOperator_unique μ R _ (markedComplexKernelOp_rep μ R hR.measurable c hc hRc)
  have eB := cutRowOperator_unique μ Q _ (markedComplexKernelOp_rep μ Q hQ (d*d) (mul_nonneg hd hd) hQd)
  have hs : Summable (fun j => ‖⟪e j, A (B (e j))⟫_ℂ‖) := by
    dsimp only [A,B]
    rw [eA,eB]
    exact (markedHilbertParseval e _ _
      (markedComplexKernelHS μ R hR.measurable c hc hRc e).1
      ((Equiv.prodComm κ κ).summable_iff.mpr
        (markedComplexKernelHS μ Q hQ (d*d) (mul_nonneg hd hd) hQd e).1)).1
  have hx : B = T^2 := cleanSquare haar β hβ
  have hT := supported_of_PRP haar T (clean_PRP haar β hβ)
  have hB : ((V).starProjection.comp B).comp (V).starProjection = B := by
    rw [hx]
    apply ContinuousLinearMap.ext
    intro x
    simp only [pow_two,mul_apply_eq_comp,ContinuousLinearMap.comp_apply]
    rw [(V).starProjection_eq_self_iff.mpr (hT.1 _)]
    have he := DFunLike.congr_fun (clean_PRP (L := L) haar β hβ) x
    change (V).starProjection (T ((V).starProjection x)) = T x at he
    rw [(V).starProjection_eq_self_iff.mpr (hT.1 _)] at he
    rw [he]
  have hcB : compress V B = physicalTransferC (L := L) haar β ^ 2 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (V).starProjection (B x) = (((compress V T)^2) x : Lp ℂ 2 μ)
    rw [compress_pow_apply V T (fun x => hT.1 _) 2, hx]
    apply (V).starProjection_eq_self_iff.mpr
    simp only [pow_two,mul_apply_eq_comp]
    exact hT.1 _
  have hh := compressionDiagonal V b e f hbe horth A B hB hs
  rw [hcB] at hh
  exact hh

end PublicTrace

#print axioms physical_re_im
#print axioms cut_diagonal_physical

section Native
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped Matrix.Norms.Frobenius
local instance nativeProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance nativeLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance nativeRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)

private theorem wordContinuous {g : GaugeGroup} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k r : ℕ) :
    let w := nativeWord F H β k r
    let K := compressedFamily (leafPublic g a n) w
    ∀ t, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => K t z.1 z.2) := by
  dsimp only
  intro t
  let w := nativeWord F H β k r
  let i := (ZMod.finEquiv w.length).symm t
  have hm : w.get i ∈ w := List.get_mem w i
  have hF : Continuous (Function.uncurry (F.reflect.pulse β)) := YM.Slice.testB_cont β F.reflect.symbol F.reflect.reads
  have hF' : Continuous (Function.uncurry (YM.TimeKernel.op (F.pulse β))) := by simpa only [YM.Slice.Brick.reflect_pulse] using hF
  have hH : Continuous (Function.uncurry (H.pulse β)) := YM.Slice.testB_cont β H.symbol H.reads
  have ht : Continuous (Function.uncurry (YM.Slice.heat (n := n) (G := g.core) a β)) := YM.Slice.heat_cont a β
  have hmem : ∀ f ∈ w, Continuous (Function.uncurry f) := by
    intro f hf
    have hc : f = YM.TimeKernel.op (F.pulse β) ∨ f = H.pulse β ∨ f = YM.Slice.heat a β := by
      simp only [w,nativeWord,List.mem_cons,List.mem_append,List.mem_replicate] at hf
      tauto
    rcases hc with h | h | h
    · simpa only [h] using hF'
    · simpa only [h] using hH
    · simpa only [h] using ht
  change Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
    w.get i ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2))
  exact (hmem _ hm).comp (((continuous_leafPublic_inv g a n).comp continuous_fst).prodMk
    ((continuous_leafPublic_inv g a n).comp continuous_snd))

/-- The absolutely convergent native smeared trace in any complex Gauss basis,
with the original full torus partition function. -/
theorem nativePhysicalTrace {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (Q W : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k r : ℕ)
    (hf : stemFits C Q N p 0 (m+1))
    (hv : stemFits C W N p (k : Per (C.side N p)) (l+1))
    (hPeriod : (m+1)+k+(l+1)+r=(C.side N p).val)
    (hβ : 0 ≤ C.beta N p) (hclean : 2 ≤ k ∨ 2 ≤ r)
    (b : HilbertBasis ι ℂ (gaugeSector (L := (C.side N p).val) g.core.probHaar)) :
    let n := C.side N p
    let β := C.beta N p
    let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
    let V := gaugeSector (L := n.val) g.core.probHaar
    let Tg := physicalTransferC (L := n.val) g.core.probHaar β
    let Z := rectangularWilsonPartition g n.val n.val β g.core.probHaar
    0 < Z ∧ ∃ K : WilsonSlice g n.val × WilsonSlice g n.val → ℂ,
      Continuous K ∧
      let R := cutRowOperator μ K
      Summable (fun i => ‖⟪b i, compress V R ((Tg ^ 2) (b i))⟫_ℂ‖) ∧
      YM.Extraction.Order.smears C N p (tied Q.v W.v a) (withOther Q W) =
        Z⁻¹ • (∑' i, ⟪b i, compress V R ((Tg ^ 2) (b i))⟫_ℂ) := by
  dsimp only
  let n := C.side N p
  let β := C.beta N p
  let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
  let V := gaugeSector (L := n.val) g.core.probHaar
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  obtain ⟨s,e,f,hbe,horth⟩ := adapted V b
  obtain ⟨hZ,F,H,hF,hH,hQ,hW,c,hD,h0⟩ :=
    nativeDoubledSmearThermalTrace C N p Q W makes hq hs m l k r hf hv hPeriod hβ hclean e
  let w := nativeWord F H β k r
  let K := compressedFamily (leafPublic g a n) w
  let R := restRibbonKernel μ K c hD (fun _ => 1)
  have hc : Continuous R := restRibbonKernelCont μ K (wordContinuous F H β k r) c hD (fun _ => 1)
  obtain ⟨hSum,hEqual⟩ := cut_diagonal_physical g.core.probHaar β hβ b e f hbe horth R hc
  let Z := rectangularWilsonPartition g n.val n.val β g.core.probHaar
  refine ⟨hZ,R,hc,hSum,?_⟩
  have hh := congrArg (fun z : ℂ => Z⁻¹ • z) hEqual
  exact h0.trans hh

end Native

#print axioms nativePhysicalTrace
end YangMills.PurityGap.Packet4.PhysicalDiagonal
