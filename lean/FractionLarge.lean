import FractionWilson
import FractionCertificates
import RateWilson

/-! No asymptotic assumption occurs in the finite implication itself.
Its integer lower cutoff is independent of every Wilson family. -/
noncomputable section
namespace YangMills.PurityGap.Fraction
open MeasureTheory YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem finite {s u : ℝ} {n : ℕ} (h : Certified s n u) (hu : u ≤ 1/8194) :
    ∃ N : ℕ, ∀ {g : GaugeGroup} (W : WilsonFamily g) (k p P : ℕ) (T : ℝ),
      0 ≤ W.beta k p → 3 ≤ P → N ≤ P → (P:ℝ) ≤ ((W.denominator k).val:ℝ)*T →
      SeedAt W k p P s →
      Rate.Initial W u ((4/3:ℝ)^n*T) k p ∧ SeedRow W (1/4097) ((4/3:ℝ)^n*T) k p := by
  obtain ⟨y,hch,hy⟩ := h
  obtain ⟨N,hN⟩ := bound hch
  refine ⟨N,?_⟩
  intro g W k p P T hβ hP hNP hcap hs
  letI : IsProbabilityMeasure W.haar := W.probability
  letI : W.haar.IsHaarMeasure := W.invariantHaar
  letI : W.haar.IsMulRightInvariant := publicHaar_rightInvariant g W.haar
  let t := P - 2
  let j := next^[n] t
  have he : t+2 = P := by dsimp [t]; omega
  have hh : SeedAt W k p (t+2) s := by rw [he]; exact hs
  obtain ⟨_,_,hd⟩ := hh
  have h₀ : defect W.haar (W.beta k p) hβ (aCube (aDouble t)) t ≤ s := by
    rw [defect_eq_log]; exact hd
  have hj : excess W.haar (W.beta k p) hβ (aCube (aDouble j)) j ≤ u :=
    (hN W.haar (W.beta k p) hβ t (by omega) h₀).trans hy
  have hc : ((j+2:ℕ):ℝ) ≤ ((W.denominator k).val:ℝ)*((4/3:ℝ)^n*T) := by
    have hm : aLengthR t ≤ ((W.denominator k).val:ℝ)*T := by
      change ((t+2:ℕ):ℝ) ≤ _
      rw [he]; exact hcap
    exact (length_bound t n).trans ((mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (4/3:ℝ)^n by positivity)).trans_eq (by ring))
  have hl : 3 ≤ j+2 := hP.trans (he.symm.le.trans (Nat.add_le_add_right (length_ge t n) 2))
  refine ⟨⟨j,hβ,hc,hj⟩,j+2,hl,hc,⟨by omega⟩,⟨by omega⟩,?_⟩
  rw [← defect_eq_log W.haar (W.beta k p) hβ j]
  unfold defect
  have hl' : aX W.haar (W.beta k p) hβ (aCube (aDouble j)) j ≤ u :=
    le_trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)) hj
  linarith only [hu,hl',aX_nonneg W.haar (W.beta k p) hβ (aCube (aDouble j)) (aDouble j)]

theorem large18 :
    ∃ N : ℕ, ∀ {g : GaugeGroup} (W : WilsonFamily g) (k p P : ℕ) (T : ℝ),
      0 ≤ W.beta k p → 3 ≤ P → N ≤ P → (P:ℝ) ≤ ((W.denominator k).val:ℝ)*T →
      SeedAt W k p P (1/18) →
      SeedRow W (1/4097) ((4/3:ℝ)^13*T) k p := by
  obtain ⟨N,hN⟩ := finite cert18 (by norm_num)
  exact ⟨N,fun W k p P T hb hp hn hc h => (hN W k p P T hb hp hn hc h).2⟩

#print axioms finite
#print axioms large18
end YangMills.PurityGap.Fraction
