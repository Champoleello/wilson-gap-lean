import ComplexGroundBasis
noncomputable section
namespace YangMills.PurityGap.Packet4.TopBridge
open MeasureTheory Function PhysicalDiagonal OrderedWord MarkedGauge YMThermalHS
open YM.Lattice YM.Extraction.Banks YM.Table.Pairing
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] OrderedWord.linkProb OrderedWord.linkLeft OrderedWord.linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {g : GaugeGroup} {L : ℕ} [NeZero L]
variable (h : Measure g.image) [IsProbabilityMeasure h] [h.IsMulLeftInvariant] [h.IsMulRightInvariant]
local notation "V" => gaugeSector (L := L) h
local notation "U" => wilsonGaussSubspace (L := L) h

open scoped ENNReal
theorem sameRealTransfer (s : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    an_wilsonPhysicalTransfer (L := fun _ : Fin 3 => aLength s) h β hβ =
      wilsonPhysicalTransfer (L := (aLength s).val) h β hβ := rfl

theorem cubeGroundEq (s : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    an_physicalLambda (L := aCube s) h β hβ 0 =
      physicalLambda (L := (aLength s).val) h β hβ 0 := by
  have he : aCube s = fun _ : Fin 3 => aLength s := by funext j; fin_cases j <;> rfl
  rw [he]
  rfl

theorem squareSumEigen {ι : Type*} (e : ι → ℝ) (h0 : ∀ i, 0 ≤ e i)
    (hf : ∀ t > 0, {i | t ≤ e i}.Finite)
    (hs : Summable (fun n => (paddedEigenvalue e hf n)^2)) :
    Summable (fun i => (e i)^2) := by
  let f := paddedEigenvalue e hf
  have hei : (∑' i, (ENNReal.ofReal (e i))^2) = ∑' n, (ENNReal.ofReal (f n))^2 := by
    refine spectralPowerSumOfCounts e f 2 (by decide)
      (fun r hr => (hf r hr).subset (fun _ hx => le_of_eq hx.symm)) ?_ ?_
    · intro r hr
      haveI : Finite {i | e i = r} := Set.finite_coe_iff.mpr ((hf r hr).subset (fun _ hx => le_of_eq hx.symm))
      exact Set.finite_coe_iff.mp (Finite.of_injective _ (selectedPositiveFiberEquiv e hf hr).injective)
    · intro r hr; exact Nat.card_congr (selectedPositiveFiberEquiv e hf hr).symm
  have hfpos (n : ℕ) : 0 ≤ f n := paddedEigenvalue_nonnegative e hf n
  have hfn : (∑' n, (ENNReal.ofReal (f n))^2) ≠ ⊤ := by
    simp_rw [← ENNReal.ofReal_pow (hfpos _)]
    exact hs.tsum_ofReal_ne_top
  have hg (i : ι) : ((ENNReal.ofReal (e i))^2).toReal = (e i)^2 := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (h0 _)]
  exact (ENNReal.summable_toReal (f := fun i : ι => (ENNReal.ofReal (e i))^2) (hei ▸ hfn)).congr hg

private theorem normSquare {ι : Type*} (e : ι → ℝ) (a : ℝ)
    (hs : Summable (fun i => (e i)^2)) : Summable (fun i => (e i/a)^2) := by
  exact (hs.mul_right ((a^2)⁻¹)).congr (fun i => by rw [div_pow, div_eq_mul_inv])

set_option maxHeartbeats 1600000 in
theorem groundBasis (β : ℝ) (hβ : 0 ≤ β) :
    let D := wilsonPhysicalData (L := L) h β hβ
    let lam := physicalLambda (L := L) h β hβ 0
    ∃ (b : HilbertBasis (Σ t, D.J t) ℂ V) (o : Σ t, D.J t),
      (∀ i, b i = embedPhysical h (D.B i)) ∧ o.1 = lam ∧
      (∀ i, physicalTransferC h β (b i) = (i.1:ℂ) • b i) ∧
      (∀ i : Σ t, D.J t, i.1 / lam ∈ Set.Icc (0:ℝ) 1) ∧
      Summable (fun i : Σ t, D.J t => (i.1 / lam)^2) := by
  let D := wilsonPhysicalData (L := L) h β hβ
  let e := fun i : Σ t, D.J t => i.1
  let lam := physicalLambda (L := L) h β hβ 0
  have hpos : 0 < lam := physicalLambda_zero_pos h β hβ
  have hex : ∃ o, nextPositive e D.finiteAbove ∅ = some o := by
    cases hh : nextPositive e D.finiteAbove ∅ with
    | none =>
      change 0 < (nextPositive e D.finiteAbove ∅).elim 0 e at hpos
      simp [hh] at hpos
    | some o => exact ⟨o,rfl⟩
  obtain ⟨o,ho⟩ := hex
  have h0 : o.1 = lam := by
    change e o = (nextPositive e D.finiteAbove ∅).elim 0 e
    rw [ho]; rfl
  obtain ⟨b,hb⟩ := complexBasis h D.B
  refine ⟨b,o,hb,h0,?_,?_,?_⟩
  · intro i
    rw [hb,physical_real_intertwine h β hβ,D.eigen,embedSmul]
  · intro i
    refine ⟨div_nonneg (D.positive i) hpos.le,(div_le_one hpos).mpr ?_⟩
    rw [← h0]; exact (nextPositive_some e D.finiteAbove ho).2.2 i (Set.notMem_empty _)
  · have hs := squareSumEigen e D.positive D.finiteAbove (realPhysicalPowerSum (L := L) h β hβ 2 le_rfl).1
    exact normSquare e lam hs

#print axioms sameRealTransfer
#print axioms cubeGroundEq
#print axioms squareSumEigen
#print axioms groundBasis
end YangMills.PurityGap.Packet4.TopBridge
