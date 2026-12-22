import YM.Slice.Resident
import YM.Slice.Calendar
import SlabAdjointFromMatching

noncomputable section
open scoped Matrix.Norms.Frobenius
namespace YM.Slice.Time
open Lattice Wilson Cells MeasureTheory Measure Function
variable {n : Side} {G : Gauge}

/-- Arbitrary placement; unlike the midpoint variant, the mirrored slab generally
starts at a different residue. The edge coordinate carries the minus-one through
the pinned `opposite` map. No strict-fit claim is needed for this modular identity. -/
theorem crop_pull_exact (C : Cut n) (t : Per n) (m : ℕ) (U : Config G n) :
    crop C.pos t m (leaves C.pos (C.pullC G U)) =
      reverseF (crop C.pos (level C t - ((m+1:ℕ):Per n)) m (leaves C.pos U)) := by
  let M := leaves C.pos U
  have ht : U=chain C.pos (leaves C.pos U) := ((slice C.pos).left_inv _).symm
  have hx : leaves C.pos (C.pullC G U) = opposite C M := by
    conv_lhs => rw [ht,mirrors]
    exact (slice C.pos).apply_symm_apply _
  rw [hx]; change _ = reverseF (crop _ _ _ M)
  apply Prod.ext
  · funext i
    have hi : i.val ≤ m+1 := by omega
    simp [crop,opposite,reverseF,level,Nat.cast_sub hi]
    congr 2; ring
  · funext i
    have hi : i.val ≤ m := by omega
    simp [crop,opposite,reverseF,level,Nat.cast_sub hi]
    congr 3; ring

theorem brick_reflection_actual (C : Cut n) (B : Brick C.pos G n)
    (t : Per n) (U : Config G n) :
    star (B.value t (C.pullC G U)) = B.reflect.value (level C t - (B.width:Per n)) U := by
  unfold Brick.value; rw [crop_pull_exact]; rfl

theorem zero_site_reflection_actual (C : Cut n) (hsite : C.kind = .site) (hzero : C.baseLine=0)
    (B : Brick C.pos G n) (U : Config G n) :
    star (B.value 0 (C.pullC G U)) = B.reflect.value (-(B.width:Per n)) U := by
  rw [brick_reflection_actual]; simp [level,hsite,hzero,Kind.shift]

/-- Physical support in [0,w] is supplied by representing each observable as a Brick.
Order is F* followed by k free steps, H and the remaining free steps. This is
the explicit closed product integral, not yet an abstract trace-class statement. -/
theorem reflected_twoBrick_cycle (C : Cut n) (hsite : C.kind = .site) (hzero : C.baseLine=0)
    (F H : Brick C.pos G n) (k r : ℕ) (β : ℝ)
    (hM : F.width+k+H.width+r=n.val) :
    (partition G n β : ℂ) * moment β (fun U =>
      star (F.value 0 (C.pullC G U)) * H.value (k:Per n) U) =
      TimeKernel.closed (trans n G C.pos)
        (TimeKernel.op (F.pulse β) :: (List.replicate k (heat C.pos β) ++
          H.pulse β :: List.replicate r (heat C.pos β))) := by
  let step := Brick.step C.pos G n
  let tour := F.reflect :: (List.replicate k step ++ H :: List.replicate r step)
  have length : duration tour = n.val := by simp [tour,step,starts]; omega
  have equation := closed_eval tour β (-(F.width:Per n)) length
  have hword : word tour (-(F.width:Per n)) =
      (fun U => star (F.value 0 (C.pullC G U)) * H.value (k:Per n) U) := by
    funext U
    rw [zero_site_reflection_actual C hsite hzero]
    simp [tour,step,read,distributed,crossing]
  rw [hword] at equation
  simpa [tour,step,cores] using equation

end YM.Slice.Time
namespace YangMills.PurityGap
open MeasureTheory YM YM.Lattice YM.Slice
variable {n : Side} {a : Axis} {G : Gauge}

theorem nativeSlabAdjoint (D : Brick a G n) (β : ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ z : Leaf G a n × Leaf G a n, ‖D.pulse β z.1 z.2‖ ≤ C) :
    ∃ (hK : Measurable (Function.uncurry (D.pulse β)))
      (hJ : Measurable (Function.uncurry (D.reflect.pulse β)))
      (hR : ∀ z : Leaf G a n × Leaf G a n, ‖D.reflect.pulse β z.1 z.2‖ ≤ C),
      markedComplexKernelOp (trans n G a) _ hJ C hC hR =
        (markedComplexKernelOp (trans n G a) _ hK C hC hB).adjoint := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  have hK := (testB_cont β D.symbol D.reads).measurable
  have hJ := (testB_cont β D.reflect.symbol D.reflect.reads).measurable
  have hflip (z : Leaf G a n × Leaf G a n) :
      D.reflect.pulse β z.1 z.2 = star (D.pulse β z.2 z.1) := by
    rw [Brick.reflect_pulse]; rfl
  have hR (z : Leaf G a n × Leaf G a n) : ‖D.reflect.pulse β z.1 z.2‖ ≤ C := by
    rw [hflip,norm_star]; exact hB z.swap
  exact ⟨hK,hJ,hR,markedSlabAdjoint_of_flip (trans n G a) _ _ hK hJ C hC hB hR hflip⟩

end YangMills.PurityGap
#print axioms YM.Slice.Time.crop_pull_exact
#print axioms YM.Slice.Time.zero_site_reflection_actual
#print axioms YM.Slice.Time.reflected_twoBrick_cycle
#print axioms YangMills.PurityGap.nativeSlabAdjoint
