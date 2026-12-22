import CenterFlips

/-! No assumption on the size of the original defect. At fixed volume
and time a positive fraction of the doubled trace is lost as β increases. -/
noncomputable section
namespace YangMills.PurityGap.Center
open MeasureTheory TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {g : GaugeGroup}

theorem trivial_energy (g : GaugeGroup) (L M : ℕ) [NeZero L] [NeZero M] :
    rectangularWilsonEnergy (g := g) (L := L) (M := M) (fun _ => 1) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  change pubDefect g (rectPlaquette (fun _ : RectSite L M × Fin 4 => (1 : g.image))
    p.1 p.2.val.1 p.2.val.2) = 0
  have hn : ((g.n+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [rectPlaquette, inv_one, mul_one]
  unfold pubDefect
  have he : (1 : g.image).val.val.trace.re = ((g.n+1:ℕ):ℝ) := by simp [Matrix.trace_one]
  rw [he, div_self hn, sub_self]

variable (μ : Measure g.image) [IsProbabilityMeasure μ]

theorem loop_eq (L M : ℕ) [NeZero L] [NeZero M] (β : ℝ) (hb : 0 ≤ β) :
    loop (sliceMeasure μ L) (positiveKernel μ L β) M =
      rectangularWilsonPartition g L M β μ := by
  rw [rectangular_partition_kernel]
  unfold positiveKernel
  rw [max_eq_left hb]
  exact (cycleZMod_eq_cycleFin (sliceMeasure μ L) M (publicWilsonKernel β μ)).symm

variable [μ.IsHaarMeasure]

theorem loop_subexp (L M : ℕ) [NeZero L] [NeZero M] :
    SubexpLower (fun β => loop (sliceMeasure μ L) (positiveKernel μ L β) M) := by
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (RectSite L M × Fin 4) := Finite.to_countable
  letI : OpensMeasurableSpace (RectLinks g.image L M) := Pi.opensMeasurableSpace
  intro ε he
  obtain ⟨d,hd,h⟩ := subexp (Measure.pi (fun _ : RectSite L M × Fin 4 => μ))
    _ (Gibbs.continuous_energy g L M) _ (trivial_energy g L M) ε he
  refine ⟨d,hd,fun β hb => ?_⟩
  change _ ≤ loop (sliceMeasure μ L) (positiveKernel μ L β) M
  rw [loop_eq μ L M β hb]
  exact h β hb

/-- B depends on both finite lengths. This result is independent of the tuning. -/
theorem fixed_box (ρ : g.image →* Mat) (z : g.image) (hz : ρ z = -1)
    (hc : ∀ a, Commute z a) (L P : ℕ) [NeZero L] [NeZero P] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ β ≥ B,
      rectangularWilsonPartition g L (2*(2*P)) β μ <
        (7/8:ℝ) * (rectangularWilsonPartition g L (2*P) β μ)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne P)
  letI : CompactSpace g.image := publicGaugeCompact g
  letI : SecondCountableTopology g.image := publicGaugeSecondCountable g
  letI : Countable (Spatial L × Fin 3) := Finite.to_countable
  letI : OpensMeasurableSpace (Slice g.image L) := Pi.opensMeasurableSpace
  obtain ⟨B,hB,h⟩ := loss (sliceMeasure μ L) (R := orbit)
    (fun {_ _ _} h k => orbit_trans h k) (wilsonBarrier μ L)
    (wilson_cont μ L) (wilson_symm μ) (flipped z) (flip_cont z)
    (flip_preserving μ z) (kernel_flip μ z hc) (missing_cut ρ z hz) n
    (loop_subexp μ L (2*(n+1)))
  refine ⟨B,hB,fun β hb => ?_⟩
  have hi := h β hb
  rw [loop_eq μ _ _ β (hB.trans hb),loop_eq μ _ _ β (hB.trans hb)] at hi
  exact hi

#print axioms loop_eq
#print axioms loop_subexp
#print axioms fixed_box
end YangMills.PurityGap.Center
