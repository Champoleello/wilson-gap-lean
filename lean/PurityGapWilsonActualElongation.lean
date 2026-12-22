import PurityGapWilsonDirectionalZeta

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace YangMills.PurityGap

def aLength (n : ℕ) : ℕ+ := ⟨n+2, by omega⟩
def aLengthR (n : ℕ) : ℝ := ((aLength n).val : ℝ)
def aStretch (L : Fin 3 → ℕ+) (i : Fin 3) (n : ℕ) : Fin 3 → ℕ+ :=
  Function.update L i (aLength n)

theorem aStretch_swap (L : Fin 3 → ℕ+) (i : Fin 3) (p q : ℕ) :
    aExtents (aStretch L i p) (aLength q) ∘ Equiv.swap i.castSucc (Fin.last 3) =
      aExtents (aStretch L i q) (aLength p) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Function.comp_apply, Equiv.swap_apply_right, aExtents, Fin.lastCases_last,
      Fin.lastCases_castSucc, aStretch, Function.update_self]
  · by_cases h : j = i
    · subst j
      simp only [Function.comp_apply, Equiv.swap_apply_left, aExtents, Fin.lastCases_last,
        Fin.lastCases_castSucc, aStretch, Function.update_self]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (fun hh => h (Fin.castSucc_inj.mp hh)) (Fin.castSucc_ne_last j)]
      simp only [aExtents, Fin.lastCases_castSucc, aStretch, Function.update_of_ne h]

theorem aStretch_card (L : Fin 3 → ℕ+) (i : Fin 3) (n : ℕ) :
    Fintype.card (ASpatial (aStretch L i n)) =
      (aLength n).val * ∏ j ∈ Finset.univ.erase i, (L j).val := by
  classical
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [aStretch, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

section
variable {g : GaugeGroup}
variable (haar : Measure g.image) [IsProbabilityMeasure haar]
variable [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
variable (β : ℝ) (hβ : 0 ≤ β)

def aX (L : Fin 3 → ℕ+) (n : ℕ) : ℝ := by
  letI : NeZero (n+2) := ⟨by omega⟩
  exact Real.log (an_normalizedTrace (L := L) haar β hβ (n+2))

def aGroundLog (L : Fin 3 → ℕ+) : ℝ :=
  Real.log (an_physicalLambda (L := L) haar β hβ 0)

theorem aX_nonneg (L : Fin 3 → ℕ+) (t : ℕ) : 0 ≤ aX haar β hβ L t := by
  letI : NeZero (t+2) := ⟨by omega⟩
  exact Real.log_nonneg (an_normalizedTrace_one_le haar β hβ _ (by omega))

theorem aX_antitone (L : Fin 3 → ℕ+) : Antitone (aX haar β hβ L) := by
  intro p q hpq
  letI : NeZero (p+2) := ⟨by omega⟩
  letI : NeZero (q+2) := ⟨by omega⟩
  exact Real.log_le_log ((zero_lt_one : (0 : ℝ) < 1).trans_le
    (an_normalizedTrace_one_le haar β hβ (q+2) (by omega)))
    (an_normalizedTrace_antitone haar β hβ (p+2) (q+2) (by omega) (by omega))

theorem aLogZ_eq (L : Fin 3 → ℕ+) (n : ℕ) :
    Real.log (aPartition g (aExtents L (aLength n)) β haar) =
      aLengthR n * aGroundLog haar β hβ L + aX haar β hβ L n := by
  rw [aPartition_at_rect]
  exact an_logPartition_split haar β hβ (n+2) (by omega)

theorem aStretch_exchange (L : Fin 3 → ℕ+) (i : Fin 3) (p q : ℕ) :
    aLengthR q * aGroundLog haar β hβ (aStretch L i p) + aX haar β hβ (aStretch L i p) q =
    aLengthR p * aGroundLog haar β hβ (aStretch L i q) + aX haar β hβ (aStretch L i q) p := by
  rw [← aLogZ_eq, ← aLogZ_eq]
  have h := aPartition_swap g (aExtents (aStretch L i p) (aLength q)) i β haar
  rw [aStretch_swap] at h
  rw [h]

theorem aStretch_bddBelow (L : Fin 3 → ℕ+) (i : Fin 3) :
    BddBelow (Set.range fun n => aGroundLog haar β hβ (aStretch L i n) / aLengthR n) := by
  let c : ℝ := (∏ j ∈ Finset.univ.erase i, (L j).val : ℕ)
  refine ⟨-(β * (2*c*Fintype.card Directions)), ?_⟩
  rintro _ ⟨n,rfl⟩
  have hp : 0 < aLengthR n := by unfold aLengthR aLength; positivity
  apply (le_div_iff₀ hp).2
  have h := an_logLeading_lower (L := aStretch L i n) haar β hβ
  rw [aStretch_card, Nat.cast_mul] at h
  unfold c aLengthR aGroundLog
  nlinarith only [h]

theorem aStretch_directionalZeta_limit (L : Fin 3 → ℕ+) (i : Fin 3) (t : ℕ) :
    Tendsto (fun n => aX haar β hβ (aStretch L i n) t / aLengthR n) atTop
      (𝓝 (directionalZeta aLengthR (fun n => aGroundLog haar β hβ (aStretch L i n)) t)) :=
  directionalZeta_as_limit aLengthR
    (fun n => aGroundLog haar β hβ (aStretch L i n))
    (fun n => aX haar β hβ (aStretch L i n))
    (fun n => by unfold aLengthR aLength; positivity)
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    (fun n => aX_nonneg haar β hβ (aStretch L i n))
    (fun n => aX_antitone haar β hβ (aStretch L i n))
    (aStretch_exchange haar β hβ L i) (aStretch_bddBelow haar β hβ L i) t

theorem aStretch_directional_elongation (L : Fin 3 → ℕ+) (i : Fin 3) (t p q : ℕ)
    (htp : t < p) (hpq : p ≤ q) :
    aX haar β hβ (aStretch L i q) t ≤
      (aLengthR q / (aLengthR p - aLengthR t)) * aX haar β hβ (aStretch L i p) t := by
  apply directional_elongation aLengthR
    (fun n => aGroundLog haar β hβ (aStretch L i n))
    (fun n => aX haar β hβ (aStretch L i n))
    (fun n => by unfold aLengthR aLength; positivity)
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    (fun n => aX_nonneg haar β hβ (aStretch L i n))
    (fun n => aX_antitone haar β hβ (aStretch L i n))
    (aStretch_exchange haar β hβ L i) (aStretch_bddBelow haar β hβ L i)
      t p q htp.le hpq
  · intro j k hj
    unfold aLengthR aLength
    exact_mod_cast (show j+2 ≤ k+2 by omega)
  · unfold aLengthR aLength
    exact_mod_cast (show t+2 < p+2 by omega)
/-- Actual three-axis elongated box: the reference spatial side is p+2; target
sides are i+2,j+2,k+2 and the common time circumference is t+2. -/
theorem aVolume_elongation (t p i j k : ℕ) (htp : t < p)
    (hi : p ≤ i) (hj : p ≤ j) (hk : p ≤ k) :
    aX haar β hβ ![aLength i,aLength j,aLength k] t ≤
      ((aLengthR i * aLengthR j * aLengthR k) / (aLengthR p - aLengthR t)^3) *
        aX haar β hβ ![aLength p,aLength p,aLength p] t := by
  let L₀ : Fin 3 → ℕ+ := ![aLength p,aLength p,aLength p]
  let L₁ : Fin 3 → ℕ+ := ![aLength i,aLength p,aLength p]
  let L₂ : Fin 3 → ℕ+ := ![aLength i,aLength j,aLength p]
  let L₃ : Fin 3 → ℕ+ := ![aLength i,aLength j,aLength k]
  have e01 : aStretch L₀ 0 i = L₁ := by
    funext x; fin_cases x <;> simp [aStretch,L₀,L₁,Function.update]
  have e00 : aStretch L₀ 0 p = L₀ := by
    funext x; fin_cases x <;> simp [aStretch,L₀,Function.update]
  have e12 : aStretch L₁ 1 j = L₂ := by
    funext x; fin_cases x <;> simp [aStretch,L₁,L₂,Function.update]
  have e11 : aStretch L₁ 1 p = L₁ := by
    funext x; fin_cases x <;> simp [aStretch,L₁,Function.update]
  have e23 : aStretch L₂ 2 k = L₃ := by
    funext x; fin_cases x <;> simp [aStretch,L₂,L₃,Function.update]
  have e22 : aStretch L₂ 2 p = L₂ := by
    funext x; fin_cases x <;> simp [aStretch,L₂,Function.update]
  have h₁ := aStretch_directional_elongation haar β hβ L₀ 0 t p i htp hi
  have h₂ := aStretch_directional_elongation haar β hβ L₁ 1 t p j htp hj
  have h₃ := aStretch_directional_elongation haar β hβ L₂ 2 t p k htp hk
  rw [e01,e00] at h₁
  rw [e12,e11] at h₂
  rw [e23,e22] at h₃
  have hd : 0 < aLengthR p - aLengthR t := by
    unfold aLengthR aLength
    exact sub_pos.mpr (by exact_mod_cast (show t+2 < p+2 by omega))
  have hpos (n : ℕ) : 0 ≤ aLengthR n := by unfold aLengthR; positivity
  convert compose_directional_elongations
    (div_nonneg (hpos k) hd.le) (div_nonneg (hpos j) hd.le) h₃ h₂ h₁ using 1
  field_simp [hd.ne']
  ring

end

#print axioms aStretch_directionalZeta_limit
#print axioms aVolume_elongation
#print axioms aStretch_exchange
#print axioms aStretch_bddBelow
#print axioms aStretch_directional_elongation
end YangMills.PurityGap

