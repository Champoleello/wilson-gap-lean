import MinimalRightPhysical

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option Elab.async false
set_option trace.Elab.command true
set_option backward.isDefEq.respectTransparency false

private theorem finEquiv_val_local {N : ℕ} [NeZero N] (x : ZMod N) :
    ((ZMod.finEquiv N).symm x).val = x.val := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => rfl

section NativeProduct
open YM.Lattice YM.Extraction.Banks
open scoped Matrix.Norms.Frobenius
attribute [local instance] linkProb linkLeft linkRight
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar
local notation "J₀" => YM.Slice.heat (n := n) (G := g.core) a


private theorem cleanSplitAt (β : ℝ) (P S : List (LeafK g a n)) (i : ℕ) (hi : i < 2) :
    let w := P ++ [J₀ β,J₀ β] ++ S
    letI : NeZero w.length := ⟨by simp [w]⟩
    compressedFamily (leafPublic g a n) w ((P.length+i : ℕ) : ZMod w.length) =
      fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ) := by
  dsimp only
  let w := P ++ [J₀ β,J₀ β] ++ S
  letI : NeZero w.length := ⟨by simp [w]⟩
  have hn : P.length+i < w.length := by simp [w]; omega
  have hidx : ((ZMod.finEquiv w.length).symm ((P.length+i : ℕ) : ZMod w.length)) =
      (⟨P.length+i,hn⟩ : Fin w.length) := by
    apply Fin.ext
    rw [finEquiv_val_local,ZMod.val_natCast_of_lt hn]
  funext x y
  change w.get ((ZMod.finEquiv w.length).symm ((P.length+i : ℕ) : ZMod w.length))
    ((leafPublic g a n).symm x) ((leafPublic g a n).symm y) = _
  rw [hidx,List.get_eq_getElem]
  simp only [w]
  rw [List.getElem_append_left (as := P++[J₀ β,J₀ β]) (by simp; omega),
    List.getElem_append_right (as := P) (by omega)]
  let z : List (LeafK g a n) := [J₀ β,J₀ β]
  let i₁ : Fin z.length := ⟨P.length+i-P.length,by simp [z]; omega⟩
  let i₂ : Fin z.length := ⟨i,by simpa [z] using hi⟩
  have he : i₁ = i₂ := Fin.ext (by change P.length+i-P.length = i; omega)
  have hh : z.get i₂ = J₀ β := by interval_cases i <;> rfl
  have hz : z.get i₁ = J₀ β := (congrArg z.get he).trans hh
  exact (congrArg (fun f : LeafK g a n =>
    f ((leafPublic g a n).symm x) ((leafPublic g a n).symm y)) hz).trans (heat_public g a n β x y)

theorem continuousCompressedPublic (w : List (LeafK g a n)) [NeZero w.length]
    (hc : ∀ t ∈ w, Continuous (transportedLeaf g a n t)) (t : ZMod w.length) :
    Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      compressedFamily (leafPublic g a n) w t z.1 z.2) := by
  let i : Fin w.length := (ZMod.finEquiv w.length).symm t
  change Continuous (transportedLeaf g a n (w.get i))
  exact hc (w.get i) (List.get_mem w i)

theorem splitTrace (β : ℝ) (hβ : 0 ≤ β) (P S : List (LeafK g a n)) (h : 0 < (S++P).length)
    (hc : ∀ t ∈ P++[J₀ β,J₀ β]++S, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      t ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2)))
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 μn)) :
    let J := cleanKernel (L := n.val) g.core.probHaar β
    YM.TimeKernel.closed (YM.Slice.trans n g.core a) (P++[J₀ β,J₀ β]++S) =
      letI : IsProbabilityMeasure μn := inferInstanceAs
          (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
      markedDiagonal μn basis (cutRowOperator μn (splitKernel β P S h))
        (cutRowOperator μn (markedConvolution μn J J)) := by
  dsimp only
  let w := P ++ [J₀ β,J₀ β] ++ S
  letI : NeZero w.length := ⟨by simp [w]⟩
  letI : IsProbabilityMeasure μn :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let K := compressedFamily (leafPublic g a n) w
  have hK (t : ZMod w.length) : Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => K t z.1 z.2) :=
    continuousCompressedPublic w hc t
  have hc0 : K (P.length : ZMod w.length) = fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ) := by
    simpa only [Nat.add_zero] using cleanSplitAt β P S 0 (by decide)
  have hc1 : K ((P.length : ZMod w.length)+1) = fun x y => (publicWilsonKernel β g.core.probHaar x y : ℂ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using cleanSplitAt β P S 1 (by decide)
  have hN : 3 ≤ w.length := by simp [w] at h ⊢; omega
  exact (closedAsCompressedCycle (YM.Slice.trans n g.core a) μn (leafPublic g a n) w
    (leafPublic_haar g a n)).trans
    (cleanWilsonCycleDiagonal β hβ g.core.probHaar basis K hK (P.length : ZMod w.length) hN (fun _ => 1) hc0 hc1)

#print axioms splitTrace

theorem split_cont (β : ℝ) (P S : List (LeafK g a n)) (h : 0 < (S++P).length)
    (hc : ∀ t ∈ P++[J₀ β,J₀ β]++S, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      t ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2))) :
    Continuous (splitKernel β P S h) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μn :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  let w := P ++ [J₀ β,J₀ β] ++ S
  letI : NeZero w.length := ⟨by simp [w]⟩
  let K := compressedFamily (leafPublic g a n) w
  have hK (t : ZMod w.length) : Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val => K t z.1 z.2) :=
    continuousCompressedPublic w hc t
  have hN : 3 ≤ w.length := by simp [w] at h ⊢; omega
  exact restRibbonKernelCont μn K hK (P.length : ZMod w.length) hN (fun _ => 1)

end NativeProduct
end YangMills.PurityGap.Packet4.OrderedWord
