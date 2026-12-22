import CenterWilson

/-! Flips of a plane of links by a central element preserve every spatial
and mixed plaquette defect, hence the Wilson kernel and the slice measure. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {G : Type*} [Group G] {L : ℕ}

theorem mask_central (z : G) (hc : ∀ a, Commute z a) (s : Cut)
    (a : Point L × Fin 3) (b : G) : Commute (mask z s a) b := by
  unfold mask
  split
  · exact hc b
  · exact Commute.one_left _

theorem pair_move (u v a b : G) (hv : Commute v a) :
    u*a*(v*b) = u*v*(a*b) := by
  rw [mul_assoc, ← mul_assoc a, ← hv.eq, mul_assoc v, mul_assoc]

theorem rectangle_move (a b c d u v : G)
    (hu : ∀ a, Commute u a) (hv : ∀ a, Commute v a) :
    u*a*(v*b*((u*c)⁻¹*(v*d)⁻¹)) = u*v*(a*(b*(c⁻¹*d⁻¹)))*(u*v)⁻¹ := by
  have r (w x y z : G) : w*(x*(y⁻¹*z⁻¹)) = w*x*(z*y)⁻¹ := by
    rw [mul_inv_rev, mul_assoc]
  rw [r,r a b c d, pair_move _ _ _ _ (hv a), pair_move _ _ _ _ (hu d), (hv u).eq]
  group

theorem mixed_move (a b c d u : G) (hu : ∀ a, Commute u a) :
    u*a*(b*(u*c)*d⁻¹)⁻¹ = u*(a*(b*c*d⁻¹)⁻¹)*u⁻¹ := by
  rw [← mul_assoc b u, ← (hu b).eq]
  group

variable {g : GaugeGroup}

theorem spatial_flip (z : g.image) (hc : ∀ a, Commute z a) (s : Cut)
    (A : Slice g.image L) (x : Point L) (i j : Fin 3) (hne : i ≠ j) :
    spatialDefect (g := g) (flipped z s A) x i j = spatialDefect (g := g) A x i j := by
  unfold spatialDefect pubDefect flipped
  rw [mask_perp _ _ _ i j hne, mask_perp _ _ _ j i hne.symm,
      rectangle_move _ _ _ _ _ _ (mask_central z hc s _) (mask_central z hc s _),
      public_trace_conjugate]

variable [NeZero L]

theorem slice_flip (z : g.image) (hc : ∀ a, Commute z a) (s : Cut)
    (A : Slice g.image L) :
    sliceEnergy (g := g) (flipped z s A) = sliceEnergy (g := g) A := by
  apply Finset.sum_congr rfl
  intro x _
  rw [spatial_flip z hc _ _ _ 0 1 (by decide), spatial_flip z hc _ _ _ 0 2 (by decide),
      spatial_flip z hc _ _ _ 1 2 (by decide)]

theorem ribbon_flip (z : g.image) (hc : ∀ a, Commute z a) (s : Cut)
    (A B : Slice g.image L) (H : Spatial L → g.image) :
    ribbonEnergy (g := g) (flipped z s A) (flipped z s B) H = ribbonEnergy (g := g) A B H := by
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  unfold pubDefect flipped
  rw [mixed_move _ _ _ _ _ (mask_central z hc s _), public_trace_conjugate]

variable (μ : Measure g.image)

theorem kernel_flip (z : g.image) (hc : ∀ a, Commute z a) (β : ℝ) (s : Cut)
    (A B : Slice g.image L) :
    positiveKernel μ L β (flipped z s A) (flipped z s B) = positiveKernel μ L β A B := by
  unfold positiveKernel publicWilsonKernel
  apply integral_congr_ae
  filter_upwards with H
  unfold balancedRibbonWeight
  rw [slice_flip z hc,slice_flip z hc,ribbon_flip z hc]

omit [NeZero L] in
theorem flip_cont (z : g.image) (s : Cut) :
    Continuous (flipped (L := L) z s) := by
  exact continuous_const.mul continuous_id

abbrev sliceMeasure (L : ℕ) [NeZero L] : Measure (Slice g.image L) :=
  Measure.pi (fun _ : Spatial L × Fin 3 => μ)

theorem flip_preserving [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (z : g.image) (s : Cut) :
    MeasurePreserving (flipped z s) (sliceMeasure μ L) (sliceMeasure μ L) := by
  letI : (sliceMeasure μ L).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : Spatial L × Fin 3 => μ)
  exact measurePreserving_mul_left (sliceMeasure μ L) (mask z s)

#print axioms spatial_flip
#print axioms kernel_flip
#print axioms flip_preserving
end YangMills.PurityGap.Center
