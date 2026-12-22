import CoordinateSeed
/- Candidate source, waiting for serial replay. All Haar and beta are the actual cutoff values. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace YangMills.PurityGap.Packet4
open MeasureTheory
open YM.Lattice
open scoped BigOperators Matrix.Norms.Frobenius

variable (g : GaugeGroup) (a : YM.Axis) (n : Side)

@[simp] theorem rowIndex_apply (x : YM.Slice.Row a n) (i : Fin 3) :
    rowIndex a n x i = x (transverse a i) := rfl

theorem rowIndex_forward (x : YM.Slice.Row a n) (i : Fin 3) :
    rowIndex a n (YM.Slice.forward a x (transverse a i)) =
      rowIndex a n x + Pi.single i 1 := by
  ext j
  by_cases hij : j = i
  · subst j
    simp [YM.Slice.forward]
  · have hb : transverse a j ≠ transverse a i :=
      fun h => hij ((transverse a).injective h)
    simp [YM.Slice.forward, hij, hb]

@[simp] theorem leafPublic_inv_apply (X : WilsonSlice g n.val)
    (x : YM.Slice.Row a n) (i : Fin 3) :
    (leafPublic g a n).symm X (x, transverse a i) = X (rowIndex a n x,i) := by
  change X (rowIndex a n x, (transverse a).symm (transverse a i)) = _
  rw [(transverse a).symm_apply_apply]

@[simp] theorem threadPublic_inv_apply (H : Spatial n.val → g.image)
    (x : YM.Slice.Row a n) :
    (threadPublic g a n).symm H x = H (rowIndex a n x) := rfl

theorem continuous_leafPublic_inv : Continuous (leafPublic g a n).symm := by
  refine continuous_pi fun p => ?_
  change Continuous (fun X : WilsonSlice g n.val => X (tileIndex a n p))
  exact continuous_apply _

abbrev OrderedSpatialPair := {ij : Fin 3 × Fin 3 // ij.1 < ij.2}

def orderedSpatialPairIndex : Fin 3 → OrderedSpatialPair :=
  ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(1,2), by decide⟩]

private theorem orderedSpatialPairIndex_bijective :
    Function.Bijective orderedSpatialPairIndex := by decide

def transversePair : OrderedSpatialPair ≃ YM.Slice.Pair a :=
  ((transverse a).toEquiv.prodCongr (transverse a).toEquiv).subtypeEquiv
    (fun ij => ((transverse a).lt_iff_lt (x := ij.1) (y := ij.2)).symm)

theorem potential_public (A : WilsonSlice g n.val) :
    YM.Slice.potential a ((leafPublic g a n).symm A) = sliceEnergy A := by
  classical
  unfold YM.Slice.potential sliceEnergy
  let e := (rowIndex a n).symm.prodCongr
    ((Equiv.ofBijective orderedSpatialPairIndex orderedSpatialPairIndex_bijective).trans
      (transversePair a))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let f := fun ij : OrderedSpatialPair =>
    g.core.price (YM.Slice.smallLoop a ((leafPublic g a n).symm A)
      ((rowIndex a n).symm x, transversePair a ij))
  change (∑ i : Fin 3, f (orderedSpatialPairIndex i)) = _
  have hf (ij : OrderedSpatialPair) : f ij = spatialDefect A x ij.val.1 ij.val.2 := by
    rcases ij with ⟨⟨i,j⟩,h⟩
    change g.core.price (YM.Slice.smallLoop a ((leafPublic g a n).symm A)
      ((rowIndex a n).symm x, ⟨(transverse a i,transverse a j),_⟩)) = spatialDefect A x i j
    unfold YM.Slice.smallLoop
    dsimp only
    simp only [leafPublic_inv_apply, rowIndex_forward, Equiv.apply_symm_apply]
    simp only [spatialDefect, pubDefect, YM.Gauge.price, YM.Gauge.mat, YM.Gauge.repDim,
      GaugeGroup.core, mul_assoc]
  simp_rw [hf]
  simp [Fin.sum_univ_succ, orderedSpatialPairIndex, add_assoc]

theorem transition_public (A B : WilsonSlice g n.val) (H : Spatial n.val → g.image) :
    YM.Slice.transition a ((leafPublic g a n).symm A) ((leafPublic g a n).symm B)
      ((threadPublic g a n).symm H) = ribbonEnergy A B H := by
  classical
  unfold YM.Slice.transition ribbonEnergy
  let e := (rowIndex a n).symm.prodCongr (transverse a).toEquiv
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  change g.core.price (YM.Slice.connect a _ _ _ ((rowIndex a n).symm x,transverse a i)) = _
  unfold YM.Slice.connect
  dsimp only
  simp only [leafPublic_inv_apply, threadPublic_inv_apply, rowIndex_forward, Equiv.apply_symm_apply]
  simp only [pubDefect, YM.Gauge.price, YM.Gauge.mat, YM.Gauge.repDim,
    GaugeGroup.core, mul_inv_rev, inv_inv, mul_assoc]

theorem weight_public (β : ℝ) (A B : WilsonSlice g n.val) (H : Spatial n.val → g.image) :
    YM.Slice.weight a β ((leafPublic g a n).symm A) ((leafPublic g a n).symm B)
      ((threadPublic g a n).symm H) = balancedRibbonWeight β A B H := by
  unfold YM.Slice.weight YM.Slice.evenPart balancedRibbonWeight
  rw [potential_public, transition_public, potential_public, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem heat_public (β : ℝ) (A B : WilsonSlice g n.val) :
    YM.Slice.heat a β ((leafPublic g a n).symm A) ((leafPublic g a n).symm B) =
      (publicWilsonKernel β g.core.probHaar A B : ℂ) := by
  unfold YM.Slice.heat publicWilsonKernel
  rw [← integral_complex_ofReal]
  let D := threadPublic g a n
  let f := fun H : Spatial n.val → g.image => (balancedRibbonWeight β A B H : ℂ)
  change _ = ∫ H, f H ∂(Measure.pi fun _ => g.core.probHaar)
  calc
    _ = ∫ u, f (D u) ∂(YM.Slice.threads n g.core a) := by
      apply integral_congr_ae
      filter_upwards with u
      simpa only [f, D, MeasurableEquiv.symm_apply_apply] using
        congrArg Complex.ofReal (weight_public g a n β A B (D u))
    _ = _ := (threadPublic_haar g a n).integral_comp' f

end YangMills.PurityGap.Packet4
