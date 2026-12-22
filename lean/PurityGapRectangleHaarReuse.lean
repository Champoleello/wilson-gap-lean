import PurityGapRectangleIso

open MeasureTheory Set
open scoped BigOperators
namespace YangMills.PurityGap

variable {G : Type*} [MeasurableSpace G] {L M : ℕ} [NeZero L] [NeZero M]

theorem rasterHaar (μ : Measure G) [IsProbabilityMeasure μ] :
    MeasurePreserving (rasterEquiv G L M).symm
      ((Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L × Fin 3 => μ).prod
       (Measure.pi fun _ : ZMod M => Measure.pi fun _ : Spatial L => μ))
      (Measure.pi fun _ : RectSite L M × Fin 4 => μ) := by
  classical
  have hm : Measurable (rasterEquiv G L M).symm := by
    refine measurable_pi_lambda _ ?_
    rintro ⟨⟨x,t⟩,d⟩
    refine Fin.lastCases ?_ (fun i => ?_) d
    · simpa only [rasterEquiv, Equiv.coe_fn_symm_mk,Fin.lastCases_last,Function.comp_def] using
        (measurable_pi_apply x).comp ((measurable_pi_apply t).comp
          (measurable_snd : Measurable (Prod.snd :
            SpatialSlices G L M × TemporalSlices G L M → TemporalSlices G L M)))
    · simpa only [rasterEquiv, Equiv.coe_fn_symm_mk,Fin.lastCases_castSucc,Function.comp_def] using
        (measurable_pi_apply (x,i)).comp ((measurable_pi_apply t).comp
          (measurable_fst : Measurable (Prod.fst :
            SpatialSlices G L M × TemporalSlices G L M → SpatialSlices G L M)))
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have he : (rasterEquiv G L M).symm ⁻¹' (univ.pi S) =
      (univ.pi fun t : ZMod M => univ.pi fun xi : Spatial L × Fin 3 => S ((xi.1,t),xi.2.castSucc))
        ×ˢ (univ.pi fun t : ZMod M => univ.pi fun x : Spatial L => S ((x,t),Fin.last 3)) := by
    ext U
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      constructor
      · intro t xi
        simpa only [rasterEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] using
          h ((xi.1,t),xi.2.castSucc)
      · intro t x
        simpa only [rasterEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last] using
          h ((x,t),Fin.last 3)
    · rintro ⟨ha,hb⟩ ⟨⟨x,t⟩,d⟩
      refine Fin.lastCases ?_ (fun i => ?_) d
      · simpa only [rasterEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last] using hb t x
      · simpa only [rasterEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] using ha t (x,i)
  rw [he, Measure.prod_prod]
  simp only [Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_castSucc]
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [← Finset.prod_mul_distrib]

end YangMills.PurityGap
#print axioms YangMills.PurityGap.rasterHaar

