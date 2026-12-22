import NativeOpenStencil
import GaussOrderedWord

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Function PhysicalDiagonal MarkedGauge
open YM.Lattice YM.Slice.OpenConcat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 12000
set_option Elab.async false
local instance openLinkProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance openLinkLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance openLinkRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μ" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "V" => gaugeSector (L := n.val) g.core.probHaar
local notation "T" => cleanTransfer (L := n.val) g.core.probHaar

local instance openHaarProb : IsProbabilityMeasure μ :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))

theorem public_open_concat (B H : YM.Slice.Brick a g.core n) (β : ℝ) :
    publicPulse (g := g) a n (concat B H) β =
      markedConvolution μ (publicPulse (g := g) a n B β) (publicPulse (g := g) a n H β) := by
  funext z
  let e := leafPublic g a n
  let f (z' : YM.Slice.Leaf g.core a n) :=
    B.pulse β (e.symm z.1) z' * H.pulse β z' (e.symm z.2)
  change (concat B H).pulse β (e.symm z.1) (e.symm z.2) = _
  rw [concat_pulse]
  change (∫ z', f z' ∂YM.Slice.trans n g.core a) = ∫ z', f (e.symm z') ∂μ
  exact ((leafPublic_haar g a n).symm.integral_comp' f).symm

/-- Operator version on the same ambient Haar L² space, before physical compression. -/
theorem slabC_concat (B H : YM.Slice.Brick a g.core n) (β : ℝ) :
    slabC (g := g) (concat B H) β = slabC (g := g) B β * slabC (g := g) H β := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  unfold slabC
  rw [public_open_concat]
  exact row_comp μ _ _ (pulse_cont B β) (pulse_cont H β)

@[simp] theorem slabC_reflect (B : YM.Slice.Brick a g.core n) (β : ℝ) :
    slabC (g := g) B.reflect β = (slabC (g := g) B β).adjoint := by
  let row := rowOf μ (leafPublic g a n)
  have he := congrArg row (YM.Slice.Brick.reflect_pulse B β)
  change row (B.reflect.pulse β) = _
  exact he.trans (slabFlip (g := g) B β)

@[simp] theorem slabC_free (β : ℝ) : slabC (g := g) (YM.Slice.Brick.step a g.core n) β = T β := by
  let row := rowOf μ (leafPublic g a n)
  have he := congrArg row (YM.Slice.Brick.step_pulse (a := a) (G := g.core) (n := n) β)
  change row ((YM.Slice.Brick.step a g.core n).pulse β) = _
  exact he.trans (cleanRow (g := g) (a := a) (n := n) β)

@[simp] theorem slabC_appendSteps (B : YM.Slice.Brick a g.core n) (k : ℕ) (β : ℝ) :
    slabC (g := g) (appendSteps B k) β = slabC (g := g) B β * (T β)^k := by
  induction k with
  | zero => simp [appendSteps]
  | succ k ih => simp [appendSteps, slabC_concat, ih, pow_succ, mul_assoc]

set_option maxHeartbeats 600000 in
theorem slabG_placement (B : YM.Slice.Brick a g.core n) (k cap : ℕ) (β : ℝ)
    (hB : ∀ x : V, slabC (g := g) B β x ∈ V)
    (hBt : ∀ x : V, (slabC (g := g) B β).adjoint x ∈ V)
    (hT : ∀ x : V, T β x ∈ V) :
    slabG (g := g) (placement B k cap) β =
    (slabG (g := g) B β).adjoint * (compress V (T β))^k *
      slabG (g := g) B β * (compress V (T β))^(cap-k) := by
  let A := slabC (g := g) B β
  let L := T β
  let P := compress V
  have he : slabC (g := g) (placement B k cap) β = A.adjoint * L^k * A * L^(cap-k) := by
    simp only [placement,slabC_appendSteps,slabC_concat,slabC_reflect,A,L]
  calc
    _ = P (A.adjoint * L^k * A * L^(cap-k)) := congrArg P he
    _ = P A.adjoint * (P L)^k * P A * (P L)^(cap-k) :=
      compress_word V A.adjoint L A hBt hT hB k (cap-k)
    _ = (P A).adjoint * (P L)^k * P A * (P L)^(cap-k) :=
      congrArg (fun J => J * (P L)^k * P A * (P L)^(cap-k)) (compress_adjoint V A)


section Linearity
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] [SecondCountableTopology X] [FirstCountableTopology X]
    (ν : Measure X) [IsProbabilityMeasure ν]

private theorem cutRep (K : X × X → ℂ) (hK : Continuous K) (f : Lp ℂ 2 ν) :
    (fun x => (cutRowOperator ν K f) x) =ᵐ[ν] markedComplexRow ν K f := by
  obtain ⟨b,hb,hbK⟩ := markedCompactNormBound K hK
  rw [cutRowOperator_unique ν K _ (markedComplexKernelOp_rep ν K hK.measurable b hb hbK)]
  exact markedComplexKernelOp_rep ν K hK.measurable b hb hbK f

set_option maxHeartbeats 70000 in
private theorem cutSum {ι : Type*} [Fintype ι] (K : ι → X × X → ℂ)
    (hK : ∀ i, Continuous (K i)) (c : ι → ℂ) :
    cutRowOperator ν (fun z => ∑ i, c i * K i z) = ∑ i, c i • cutRowOperator ν (K i) := by
  classical
  apply cutRowOperator_unique
  intro f
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have hrep : ∀ᵐ x ∂ν, ∀ i, (cutRowOperator ν (K i) f) x = markedComplexRow ν (K i) f x :=
    ae_all_iff.2 (fun i => cutRep ν (K i) (hK i) f)
  have hsmul : ∀ᵐ x ∂ν, ∀ i : ι, (c i • cutRowOperator ν (K i) f) x =
      c i * (cutRowOperator ν (K i) f) x :=
    ae_all_iff.2 fun i => Lp.coeFn_smul _ _
  filter_upwards [hrep,hsmul,Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => c i • cutRowOperator ν (K i) f)] with x he hs hsum
  rw [hsum]
  simp only [hs,he]
  unfold markedComplexRow
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i hi
    obtain ⟨b,hb,hbK⟩ := markedCompactNormBound (K i) (hK i)
    exact (markedComplexIntegrableRow ν (K i) (hK i).measurable b hbK f x).const_mul (c i)
end Linearity

private theorem slabC_combine {ι : Type*} [Fintype ι] (w : ℕ) (B : ι → YM.Slice.Brick a g.core n)
    (h : ∀ i, (B i).joints=w) (c : ι → ℂ) (β : ℝ) :
    slabC (g := g) (combine w B h c) β = ∑ i, c i • slabC (g := g) (B i) β := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let J (i : ι) := publicPulse (g := g) a n (B i) β
  have he : publicPulse (g := g) a n (combine w B h c) β =
      fun z => ∑ i, c i * J i z := by
    funext z
    exact combine_pulse w B h c β ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2)
  exact (congrArg (cutRowOperator μ) he).trans (cutSum μ J (fun i => pulse_cont (g := g) (B i) β) c)

private theorem compress_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Fintype ι] (P : Submodule ℂ E) [CompleteSpace P]
    (A : ι → E →L[ℂ] E) (c : ι → ℂ) :
    compress P (∑ i, c i • A i) = ∑ i, c i • compress P (A i) := by
  ext1 x
  simp [compress]

set_option maxHeartbeats 600000 in
theorem slabG_stencil (B : YM.Slice.Brick a g.core n) (k : Fin 3 → ℕ) (cap : ℕ)
    (h : ∀ j, k j ≤ cap) (c : Fin 3 → ℂ) (β : ℝ)
    (hB : ∀ x : V, slabC (g := g) B β x ∈ V)
    (hBt : ∀ x : V, (slabC (g := g) B β).adjoint x ∈ V)
    (hT : ∀ x : V, T β x ∈ V) :
    slabG (g := g) (stencil B k cap h c) β =
      ∑ j, c j • ((slabG (g := g) B β).adjoint * (compress V (T β))^(k j) *
        slabG (g := g) B β * (compress V (T β))^(cap-k j)) := by
  let B₀ (j : Fin 3) := placement B (k j) cap
  let L (j : Fin 3) := slabC (g := g) (B₀ j) β
  have he : slabC (g := g) (stencil B k cap h c) β = ∑ j, c j • L j :=
    slabC_combine _ B₀ _ c β
  calc
    _ = compress V (∑ j, c j • L j) := congrArg (compress V) he
    _ = ∑ j, c j • compress V (L j) := compress_sum V L c
    _ = _ := Finset.sum_congr rfl fun j _ =>
      congrArg (fun A : V →L[ℂ] V => c j • A) (slabG_placement B (k j) cap β hB hBt hT)


#print axioms public_open_concat
#print axioms slabC_concat
#print axioms slabG_placement
#print axioms slabG_stencil
end YangMills.PurityGap.Packet4.OrderedWord
