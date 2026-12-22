import GaussOrderedWord
import MinimalMembership

noncomputable section
namespace YangMills.PurityGap.Packet4.OrderedWord
open MeasureTheory Filter Function PhysicalDiagonal MarkedGauge
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 85000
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
local instance linkProb (g : GaugeGroup) : @IsProbabilityMeasure g.image inferInstance g.core.probHaar :=
  inferInstanceAs (@IsProbabilityMeasure g.core.El inferInstance g.core.probHaar)
local instance linkLeft (g : GaugeGroup) : @Measure.IsMulLeftInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulLeftInvariant g.core.El inferInstance inferInstance g.core.probHaar)
local instance linkRight (g : GaugeGroup) : @Measure.IsMulRightInvariant g.image inferInstance inferInstance g.core.probHaar :=
  inferInstanceAs (@Measure.IsMulRightInvariant g.core.El inferInstance inferInstance g.core.probHaar)
variable {g : GaugeGroup} {a : YM.Axis} {n : Side}
local notation "μn" => wilsonSpatialHaar (L := n.val) g.core.probHaar
local notation "Vn" => gaugeSector (L := n.val) g.core.probHaar
local notation "J₀" => YM.Slice.heat (n := n) (G := g.core) a


def splitKernel (β : ℝ) (P S : List (LeafK g a n)) (h : 0 < (S++P).length) :
    WilsonSlice g n.val × WilsonSlice g n.val → ℂ :=
  let w := P ++ [J₀ β,J₀ β] ++ S
  letI : NeZero w.length := ⟨by simp [w]⟩
  restRibbonKernel μn (compressedFamily (leafPublic g a n) w)
    (P.length : ZMod w.length) (by simp [w] at h ⊢; omega) (fun _ => 1)

theorem splitRow (β : ℝ) (P S : List (LeafK g a n)) (h : 0 < (S++P).length)
    (hc : ∀ t ∈ S++P, Continuous (fun z : WilsonSlice g n.val × WilsonSlice g n.val =>
      t ((leafPublic g a n).symm z.1) ((leafPublic g a n).symm z.2))) :
    cutRowOperator μn (splitKernel β P S h) = ((S++P).map (rowOf μn (leafPublic g a n))).prod := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial n.val × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (WilsonSlice g n.val) := Pi.opensMeasurableSpace
  letI : IsProbabilityMeasure μn :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Spatial n.val × Fin 3 => g.core.probHaar))
  letI : NeZero (P ++ [J₀ β,J₀ β] ++ S).length := ⟨by simp⟩
  exact orderedCut μn (leafPublic g a n) P S (J₀ β) (J₀ β) (by simp at h ⊢; omega) (fun _ => 1) hc

def prefixR (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) :=
  YM.TimeKernel.op (F.pulse β) :: (List.replicate k (J₀ β) ++ H.pulse β :: List.replicate t (J₀ β))

def prefixL (F : YM.Slice.Brick a g.core n) (β : ℝ) (t : ℕ) :=
  YM.TimeKernel.op (F.pulse β) :: List.replicate t (J₀ β)

def suffixL (H : YM.Slice.Brick a g.core n) (β : ℝ) (r : ℕ) :=
  H.pulse β :: List.replicate r (J₀ β)

theorem nativeRight_word (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) :
    nativeWord F H β k (t+2) = prefixR F H β k t ++ [J₀ β,J₀ β] ++ [] := by
  simp [nativeWord,prefixR,List.replicate_add,List.append_assoc]

theorem nativeLeft_word (F H : YM.Slice.Brick a g.core n) (β : ℝ) (t r : ℕ) :
    nativeWord F H β (t+2) r = prefixL F β t ++ [J₀ β,J₀ β] ++ suffixL H β r := by
  simp [nativeWord,prefixL,suffixL,List.replicate_add,List.append_assoc]

private theorem rightMember (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ)
    (j : LeafK g a n) (hj : j ∈ [] ++ prefixR F H β k t) :
    j ∈ nativeWord F H β k (t+2) := by
  have hp : j ∈ prefixR F H β k t := by simpa only [List.nil_append] using hj
  let w : List (LeafK g a n) := prefixR F H β k t ++ [J₀ β,J₀ β]
  have hw : j ∈ w := List.mem_append.mpr (Or.inl hp)
  have he : j ∈ w ++ [] := List.mem_append.mpr (Or.inl hw)
  exact (congrArg (fun z : List (LeafK g a n) => j ∈ z) (nativeRight_word F H β k t)).mpr he

private theorem leftMember (F H : YM.Slice.Brick a g.core n) (β : ℝ) (t r : ℕ)
    (j : LeafK g a n) (hj : j ∈ suffixL H β r ++ prefixL F β t) :
    j ∈ nativeWord F H β (t+2) r := by
  let w : List (LeafK g a n) := prefixL F β t ++ [J₀ β,J₀ β]
  have he : j ∈ w ++ suffixL H β r := by
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append.mpr (Or.inr h)
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
  exact (congrArg (fun z : List (LeafK g a n) => j ∈ z) (nativeLeft_word F H β t r)).mpr he

private theorem listProdTwo {α A : Type*} [Monoid A] (row : α → A)
    (F H J : α) (k t : ℕ) :
    (List.map row (F :: (List.replicate k J ++ H :: List.replicate t J))).prod =
      row F * (row J)^k * row H * (row J)^t := by
  simp only [List.map_cons,List.map_append,List.map_replicate,List.prod_cons,
    List.prod_append,List.prod_replicate,mul_assoc]

abbrev PubOp (g : GaugeGroup) (n : Side) :=
  Lp ℂ 2 (wilsonSpatialHaar (L := n.val) g.core.probHaar) →L[ℂ]
    Lp ℂ 2 (wilsonSpatialHaar (L := n.val) g.core.probHaar)

def rightKernel (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) :
    WilsonSlice g n.val × WilsonSlice g n.val → ℂ :=
  splitKernel β (prefixR F H β k t) [] (Nat.zero_lt_succ _)

def threeFactorWord {A : Type*} [Monoid A] (F T H : A) (k t : ℕ) : A := F*T^k*H*T^t

theorem nativeRight_row (F H : YM.Slice.Brick a g.core n) (β : ℝ) (k t : ℕ) :
    Eq (α := PubOp g n) (cutRowOperator μn (rightKernel F H β k t))
      (threeFactorWord (slabC F β).adjoint (cleanTransfer (L := n.val) g.core.probHaar β)
        (slabC H β) k t) := by
  let row : LeafK g a n → PubOp g n := rowOf μn (leafPublic g a n)
  have hc (j) (hj : j ∈ [] ++ prefixR F H β k t) : Continuous (transportedLeaf g a n j) :=
    nativeMemberContinuous F H β k (t+2) j (rightMember F H β k t j hj)
  have hcut : (cutRowOperator μn (rightKernel F H β k t) : PubOp g n) =
      (List.map row (prefixR F H β k t)).prod :=
    splitRow β (prefixR F H β k t) [] (Nat.zero_lt_succ _) hc
  let f := YM.TimeKernel.op (F.pulse β)
  let h := H.pulse β
  let j := J₀ β
  have he : (List.map row (prefixR F H β k t)).prod = threeFactorWord (row f) (row j) (row h) k t :=
    listProdTwo row f h j k t
  have hF : row f = (slabC F β).adjoint := slabFlip F β
  have hJ : row j = (cleanTransfer (L := n.val) g.core.probHaar β : PubOp g n) := cleanRow β
  have hH : row h = slabC H β := rfl
  let T : PubOp g n := cleanTransfer (L := n.val) g.core.probHaar β
  have hpair : (row f,row j,row h) = ((slabC F β).adjoint,T,slabC H β) := Prod.ext hF (Prod.ext hJ hH)
  exact hcut.trans (he.trans (congrArg (fun
    x : PubOp g n × PubOp g n × PubOp g n => threeFactorWord x.1 x.2.1 x.2.2 k t) hpair))

end NativeProduct
#print axioms nativeRight_row
end YangMills.PurityGap.Packet4.OrderedWord
