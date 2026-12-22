import PurityGapWilsonAnisotropicGround
import PurityGapWilsonDyadicAscentV4

noncomputable section
open Filter Set
open scoped Topology
namespace YangMills.PurityGap

section
variable (d g : ℕ → ℝ) (X : ℕ → ℕ → ℝ)
variable (hd : ∀ i, 0 < d i) (hdi : Tendsto (fun j => (d j)⁻¹) atTop (𝓝 0))
variable (hx : ∀ i j, 0 ≤ X i j) (hxm : ∀ i, Antitone (X i))
variable (he : ∀ i j, d j*g i+X i j = d i*g j+X j i)
variable (hb : BddBelow (Set.range fun i => g i / d i))

def directionalGroundDensity : ℝ := sInf (Set.range fun i => g i / d i)

include X hd hdi hx hxm he hb

theorem directional_rate_tendsto :
    Tendsto (fun j => g j / d j) atTop (𝓝 (directionalGroundDensity d g)) := by
  let G := fun j => g j / d j
  let e := directionalGroundDensity d g
  have hLow (j : ℕ) : e ≤ G j := csInf_le hb ⟨j,rfl⟩
  have hHi (i j : ℕ) : G j ≤ G i + (X i 0 / d i) * (d j)⁻¹ := by
    have hh : d i * g j ≤ d j * g i + X i 0 := by
      linarith only [he i j, hx j i, hxm i (Nat.zero_le j)]
    change g j / d j ≤ g i / d i + (X i 0 / d i) * (d j)⁻¹
    apply (div_le_iff₀ (hd j)).2
    calc
      _ ≤ (d j * g i + X i 0) / d i := (le_div_iff₀ (hd i)).2 (by simpa only [mul_comm] using hh)
      _ = _ := by field_simp [ne_of_gt (hd i), ne_of_gt (hd j)] <;> ring
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun j => hl.trans_le (hLow j)
  · intro u hu
    obtain ⟨v, ⟨i,rfl⟩, hi⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty G) (show sInf (Set.range G) < u from hu)
    have ht : Tendsto (fun j => G i + (X i 0 / d i) * (d j)⁻¹) atTop (𝓝 (G i)) := by
      simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hdi.const_mul (X i 0 / d i))
    filter_upwards [(tendsto_order.1 ht).2 u hi] with j hj
    exact (hHi i j).trans_lt hj

def directionalZeta (i : ℕ) : ℝ := g i - d i * directionalGroundDensity d g

theorem directionalZeta_as_limit (i : ℕ) :
    Tendsto (fun j => X j i / d j) atTop (𝓝 (directionalZeta d g i)) := by
  have ho : Tendsto (fun j => X i j / d j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (f := fun j => X i j / d j) (h := fun j => X i 0 * (d j)⁻¹)
    · simpa only [mul_zero] using hdi.const_mul (X i 0)
    · exact fun j => div_nonneg (hx i j) (hd j).le
    · intro j
      change X i j / d j ≤ X i 0 * (d j)⁻¹
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hxm i (Nat.zero_le j)) (hd j).le
  have hh : ∀ j, X j i / d j = g i - d i * (g j / d j) + X i j / d j := by
    intro j
    field_simp [ne_of_gt (hd j)]
    linarith only [he i j]
  simp_rw [hh]
  unfold directionalZeta
  simpa only [add_zero] using
    (tendsto_const_nhds.sub ((directional_rate_tendsto d g X hd hdi hx hxm he hb).const_mul (d i))).add ho

theorem directionalZeta_nonnegative (i : ℕ) : 0 ≤ directionalZeta d g i :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (directionalZeta_as_limit d g X hd hdi hx hxm he hb i)
    (fun j => div_nonneg (hx j i) (hd j).le)

theorem directionalZeta_antitone : Antitone (directionalZeta d g) := by
  intro i j hij
  exact le_of_tendsto_of_tendsto'
    (directionalZeta_as_limit d g X hd hdi hx hxm he hb j)
    (directionalZeta_as_limit d g X hd hdi hx hxm he hb i)
    (fun k => div_le_div_of_nonneg_right (hxm k hij) (hd k).le)

theorem directional_elongation (t i j : ℕ) (hti : t ≤ i) (hij : i ≤ j)
    (hdi' : Monotone d) (ht : d t < d i) :
    X j t ≤ (d j / (d i - d t)) * X i t := by
  let ζ := directionalZeta d g
  have hz0 := directionalZeta_nonnegative d g X hd hdi hx hxm he hb
  have hzm := directionalZeta_antitone d g X hd hdi hx hxm he hb
  have hex (k : ℕ) : X k t = d k * ζ t - d t * ζ k + X t k := by
    unfold ζ directionalZeta
    linear_combination he k t
  exact (elongation_from_exchange (hd t).le ht (hdi' hij)
    (hz0 t) (hzm hti) (hz0 j) (hx t i) (hxm t hij) (hex i) (hex j)).2
end

#print axioms directional_rate_tendsto
#print axioms directionalZeta_as_limit
#print axioms directional_elongation
end YangMills.PurityGap

