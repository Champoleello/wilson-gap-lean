import HeatExact
import CompressedListTransport
import SmearedCanonical

/- Packet 4 candidate. The single diagonal refers to a compressed cyclic word,
   not the marked-polynomial expansion on a physical torus of perimeter w.length. -/
noncomputable section
namespace YangMills.PurityGap.Packet4
open MeasureTheory Function
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators Matrix.Norms.Frobenius
set_option maxHeartbeats 6000000

def nativeWord {G : YM.Gauge} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a G n) (β : ℝ) (k r : ℕ) :
    List (YM.TimeKernel.K (YM.Slice.Leaf G a n)) :=
  YM.TimeKernel.op (F.pulse β) ::
    (List.replicate k (YM.Slice.heat a β) ++ H.pulse β :: List.replicate r (YM.Slice.heat a β))

@[simp] theorem nativeWord_length {G : YM.Gauge} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a G n) (β : ℝ) (k r : ℕ) :
    (nativeWord F H β k r).length = k+r+2 := by simp [nativeWord]; omega

instance {G : YM.Gauge} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a G n) (β : ℝ) (k r : ℕ) :
    NeZero (nativeWord F H β k r).length :=
  ⟨by rw [nativeWord_length]; omega⟩

private theorem leftHeatAt {G : YM.Gauge} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a G n) (β : ℝ) (k r u : ℕ) (hu : u < k) :
    (nativeWord F H β k r)[u+1]'(by rw [nativeWord_length]; omega) = YM.Slice.heat a β := by
  unfold nativeWord
  rw [List.getElem_cons_succ, List.getElem_append_left (by simpa using hu), List.getElem_replicate]

private theorem rightHeatAt {G : YM.Gauge} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a G n) (β : ℝ) (k r u : ℕ) (hu : u < r) :
    (nativeWord F H β k r)[k+(u+1)+1]'(by rw [nativeWord_length]; omega) = YM.Slice.heat a β := by
  unfold nativeWord
  rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
  simp only [List.length_replicate]
  have hv : k+(u+1)-k = u+1 := by omega
  simp [hv]

private theorem symmFinValue (d : ℕ) [NeZero d] (z : ZMod d) :
    ((ZMod.finEquiv d).symm z).val = z.val := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => rfl

private theorem cleanAt {g : GaugeGroup} {a : YM.Axis} {n : Side}
    (β : ℝ) (w : List (YM.TimeKernel.K (YM.Slice.Leaf g.core a n))) [NeZero w.length]
    (j : ℕ) (hj : j < w.length) (h : w[j]'hj = YM.Slice.heat a β) :
    compressedFamily (leafPublic g a n) w (j : ZMod w.length) =
      fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ) := by
  have hh : ((ZMod.finEquiv w.length).symm (j : ZMod w.length)) = (⟨j,hj⟩ : Fin w.length) := by
    apply Fin.ext
    rw [symmFinValue, ZMod.val_natCast_of_lt hj]
  funext x y
  unfold compressedFamily
  rw [hh, List.get_eq_getElem, h]
  exact heat_public g a n β x y

private theorem cleanPair {g : GaugeGroup} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k r : ℕ) (hclean : 2 ≤ k ∨ 2 ≤ r) :
    let w := nativeWord F H β k r
    let K := compressedFamily (leafPublic g a n) w
    ∃ c : ZMod w.length,
      K c = (fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ)) ∧
      K (c+1) = fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ) := by
  dsimp only
  let w := nativeWord F H β k r
  let clean (j : ℕ) (hj : j < w.length) (h : w[j]'hj = YM.Slice.heat a β) :=
    cleanAt β w j hj h
  have hw : w.length = k+r+2 := nativeWord_length F H β k r
  rcases hclean with hk | hr
  · refine ⟨1, ?_, ?_⟩
    · simpa using clean 1 (by omega) (leftHeatAt F H β k r 0 (by omega))
    · have he : (↑(2 : ℕ) : ZMod w.length) = 1+1 := by norm_num
      exact he ▸ clean 2 (by omega) (leftHeatAt F H β k r 1 (by omega))
  · refine ⟨(k+2 : ℕ), ?_, ?_⟩
    · simpa [Nat.cast_add, add_assoc] using
        clean (k+2) (by omega) (rightHeatAt F H β k r 0 (by omega))
    · have he : ((k+3 : ℕ) : ZMod w.length) = ((k+2 : ℕ) : ZMod w.length) + 1 := by
        rw [show k+3 = (k+2)+1 by omega, Nat.cast_add, Nat.cast_one]
      exact he ▸ clean (k+3) (by omega) (rightHeatAt F H β k r 1 (by omega))

private theorem nativeWord_comp_cont {g : GaugeGroup} {a : YM.Axis} {n : Side}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k r : ℕ) :
    let w := nativeWord F H β k r
    let K := compressedFamily (leafPublic g a n) w
    ∀ t, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => K t z.1 z.2) := by
  dsimp only
  intro t
  let w := nativeWord F H β k r
  let i := (ZMod.finEquiv w.length).symm t
  have hm : w.get i ∈ w := List.get_mem w i
  have hF : Continuous (uncurry (F.reflect.pulse β)) := YM.Slice.testB_cont β F.reflect.symbol F.reflect.reads
  have hF' : Continuous (uncurry (YM.TimeKernel.op (F.pulse β))) := by simpa only [YM.Slice.Brick.reflect_pulse] using hF
  have hH : Continuous (uncurry (H.pulse β)) := YM.Slice.testB_cont β H.symbol H.reads
  have ht : Continuous (uncurry (YM.Slice.heat (n := n) (G := g.core) a β)) := YM.Slice.heat_cont a β
  have hmem : ∀ f ∈ w, Continuous (uncurry f) := by
    intro f hf
    have hc : f = YM.TimeKernel.op (F.pulse β) ∨ f = H.pulse β ∨ f = YM.Slice.heat a β := by
      simp only [w, nativeWord, List.mem_cons, List.mem_append, List.mem_replicate] at hf
      tauto
    rcases hc with h | h | h
    · simpa only [h] using hF'
    · simpa only [h] using hH
    · simpa only [h] using ht
  change Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => w.get i ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2))
  exact (hmem _ hm).comp (((continuous_leafPublic_inv g a n).comp continuous_fst).prodMk
    ((continuous_leafPublic_inv g a n).comp continuous_snd))

private theorem nativeClosedTrace {g : GaugeGroup} {a : YM.Axis} {n : Side} {ι : Type*}
    (F H : YM.Slice.Brick a g.core n) (β : ℝ) (hβ : 0 ≤ β) (k r : ℕ)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := n.val) g.core.probHaar)))
    (hclean : 2 ≤ k ∨ 2 ≤ r) :
    let w := nativeWord F H β k r
    let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
    let K := compressedFamily (leafPublic g a n) w
    let J := fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      (publicWilsonKernel β g.core.probHaar z.1 z.2 : ℂ)
    ∃ c : ZMod w.length, ∃ hD : 3 ≤ w.length,
      YM.TimeKernel.closed (YM.Slice.trans n g.core a) w =
        markedDiagonal μ e (cutRowOperator μ (restRibbonKernel μ K c hD (fun _ => 1)))
          (cutRowOperator μ (markedConvolution μ J J)) := by
  dsimp only
  let w := nativeWord F H β k r
  let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
  letI : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
    inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
  letI : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
    inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let K := compressedFamily (leafPublic g a n) w
  have hD : 3 ≤ w.length := by
    rw [show w.length = k+r+2 from nativeWord_length F H β k r]
    omega
  obtain ⟨c,hc,hc'⟩ := cleanPair F H β k r hclean
  refine ⟨c,hD,?_⟩
  have h0 := closedAsCompressedCycle (YM.Slice.trans n g.core a) μ (leafPublic g a n) w
    (leafPublic_haar g a n)
  exact h0.trans (cleanWilsonCycleDiagonal β hβ g.core.probHaar e K
    (nativeWord_comp_cont F H β k r) c hD (fun _ => 1) hc hc')

/-- Unitary/Haar transport and exact normalization at the native finite cutoff.
The only extra cut assumption is two consecutive free ribbons on either gap. -/
theorem nativeDoubledSmearThermalTrace {g : GaugeGroup} {a : YM.Axis} {ι : Type*}
    (C : YM.Family g.core) (N p : ℕ) (Q V : YM.Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k r : ℕ)
    (hf : stemFits C Q N p 0 (m+1))
    (hv : stemFits C V N p (k : Per (C.side N p)) (l+1))
    (hPeriod : (m+1)+k+(l+1)+r=(C.side N p).val)
    (hβ : 0 ≤ C.beta N p) (hclean : 2 ≤ k ∨ 2 ≤ r)
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (wilsonSpatialHaar (L := (C.side N p).val) g.core.probHaar))) :
    let n := C.side N p
    let β := C.beta N p
    let μ := wilsonSpatialHaar (L := n.val) g.core.probHaar
    let J := fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      (publicWilsonKernel β g.core.probHaar z.1 z.2 : ℂ)
    let Z := rectangularWilsonPartition g n.val n.val β g.core.probHaar
    0 < Z ∧
    ∃ F H : YM.Slice.Brick a g.core n,
      let w := nativeWord F H β k r
      let K := compressedFamily (leafPublic g a n) w
      F.width = m+1 ∧ H.width = l+1 ∧ stem C Q N p = F.value 0 ∧
      stem C V N p = H.value (k : Per n) ∧
      ∃ c : ZMod w.length, ∃ hD : 3 ≤ w.length,
        YM.Extraction.Order.smears C N p (tied Q.v V.v a) (withOther Q V) =
          Z⁻¹ • markedDiagonal μ e (cutRowOperator μ (restRibbonKernel μ K c hD (fun _ => 1)))
            (cutRowOperator μ (markedConvolution μ J J)) := by
  dsimp only
  let n := C.side N p
  let β := C.beta N p
  let Z := rectangularWilsonPartition g n.val n.val β g.core.probHaar
  have hZ : 0 < Z := by
    rw [show Z = YM.Wilson.partition g.core n β from samePartition g n β]
    exact YM.Wilson.partition_pos β
  have hZ' : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  obtain ⟨F,H,hF,hH,hQ,hV,h0⟩ := nativeDoubledSmearCycle C Q V makes hq hs m l k r hf hv hPeriod
  obtain ⟨c,hD,h1⟩ := nativeClosedTrace F H β hβ k r e hclean
  refine ⟨hZ,F,H,hF,hH,hQ,hV,c,hD,?_⟩
  have he := h0.trans h1
  rw [← samePartition g n β] at he
  rw [Complex.real_smul, Complex.ofReal_inv, ← he]
  change _ = (Z : ℂ)⁻¹ * ((Z : ℂ) * _)
  rw [← mul_assoc, inv_mul_cancel₀ hZ', one_mul]

#print axioms nativeDoubledSmearThermalTrace
end YangMills.PurityGap.Packet4
