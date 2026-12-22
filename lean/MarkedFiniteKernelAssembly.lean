import MarkedKernelLinearity
import MarkedFiniteRankCycle
import MarkedKernelTraceContinuity

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace YangMills.PurityGap

variable {X ι I : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem markedFiniteKernelAssembly (e : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (K J : X × X → ℂ) (hK : Measurable K) (hJ : Measurable J)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ka : ∀ z, ‖K z‖ ≤ a) (jb : ∀ z, ‖J z‖ ≤ b)
    (s : Finset I) (u v : I → Lp ℂ 2 μ)
    (hJf : ∀ᵐ z ∂μ.prod μ, J z = ∑ i ∈ s, u i z.1 * star (v i z.2)) :
    markedDiagonal μ e (markedComplexKernelOp μ K hK a ha ka)
      (markedComplexKernelOp μ J hJ b hb jb) =
      ∫ z : X × X, K z * J (z.2,z.1) ∂μ.prod μ := by
  rw [markedKernelFiniteRank μ J hJ b hb jb s u v hJf]
  have hi (i : I) :
      Integrable (fun z : X × X => (star (v i z.1) * K z) * u i z.2) (μ.prod μ) := by
    refine (((((Lp.memLp (v i)).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp (u i)).integrable (by norm_num)).norm)).const_mul a).mono' ?_ ?_
    · exact ((continuous_star.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (v i)).comp_fst).mul hK.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable (u i)).comp_snd
    · filter_upwards with z
      simp only [norm_mul, norm_star]
      calc
        ‖v i z.1‖ * ‖K z‖ * ‖u i z.2‖ ≤ ‖v i z.1‖ * a * ‖u i z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (ka z) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  have ht := (markedHaarFiniteRankCycle μ e (markedComplexKernelOp μ K hK a ha ka)
    (fun x y => K (x,y)) s u v
    (fun i _ => markedComplexKernelOp_rep μ K hK a ha ka (u i))
    (fun i _ => hi i)).tsum_eq
  unfold markedDiagonal
  rw [ht]
  apply integral_congr_ae
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hJf
  filter_upwards [hswap] with z hz
  rw [show J (z.2,z.1) = _ from hz]
  rfl

#print axioms markedFiniteKernelAssembly
end YangMills.PurityGap
