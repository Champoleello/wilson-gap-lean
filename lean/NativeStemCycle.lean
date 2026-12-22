import NativeReflectedSlab
import DoubleStemPointwise
noncomputable section
namespace YM.Extraction.Banks
open Function Set MeasureTheory Filter Lattice Wilson Cells Table.Pairing WithLp
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder
variable {G : Gauge} (C : Family G) {a : Axis} {N p : ℕ}

def stemFits (Q : Table.PastTest C.book a) (N p : ℕ) (b : Per (C.side N p)) (w : ℕ) : Prop :=
  ∀ (x : Fin Q.n → Site (C.side N p)), weightValue C Q N p x ≠ 0 → ∀ i,
    ∀ z ∈ (C.localSection (Q.v i).1).footprint (x i), (z a-b).val < w

/-- Compile the modular fit from lifted centers and an integer radius on every
stencil vertex. There is no need to identify the torus representative of a sum
by fiat. The last slice in the argument is deliberately not assumed interior. -/
theorem stemFits_of_center_margins (Q : Table.PastTest C.book a)
    (b : Per (C.side N p)) (w ρ : ℕ) (hw : w ≤ (C.side N p).val)
    (hc : ∀ (x : Fin Q.n → Site (C.side N p)), weightValue C Q N p x ≠ 0 →
      ∀ i, ∃ q : ℤ, (x i) a = b + (q : Per (C.side N p)) ∧ (ρ:ℤ) ≤ q ∧ q+(ρ:ℤ)<(w:ℤ))
    (hoff : ∀ i, ∀ u ∈ (C.localSection (Q.v i).1).stencil, -(ρ:ℤ) ≤ u a ∧ u a ≤ (ρ:ℤ)) :
    stemFits C Q N p b w := by
  intro x hx i z hz
  obtain ⟨q,hq,hlo,hhi⟩ := hc x hx i
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hul,huh⟩ := hoff i u hu
  let d : ℤ := u a + q
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hd' : d.toNat < w := by dsimp [d]; omega
  have har : (wrap (C.side N p) u + x i) a-b = (d.toNat : Per (C.side N p)) := by
    change (↑(u a) + x i a) - b = _
    rw [hq,← Int.cast_natCast,Int.toNat_of_nonneg hd]; dsimp [d]; push_cast; abel
  rw [har, ZMod.val_natCast_of_lt (lt_of_lt_of_le hd' hw)]
  exact hd'

/-- Only placements with nonzero weight matter. All vertices in the footprint,
not just bases of forward links, must fit in the site window. -/
theorem stemFits_local (Q : Table.PastTest C.book a) (b : Per (C.side N p)) (w : ℕ)
    (hfit : stemFits C Q N p b w) :
    LocalOn {z : Site (C.side N p) | (z a-b).val < w} (stem C Q N p) := by
  intro U V hUV
  unfold stem
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : weightValue C Q N p x=0
  · simp [base,hx]
  unfold base; congr 1
  apply Finset.prod_congr rfl; intro i _
  exact C.localO N p (Q.v i).1 (Q.v i).2 (x i) U V (agrees_mono hUV (hfit x hx i))

theorem stemFits_brick (Q : Table.PastTest C.book a) (b : Per (C.side N p)) (m : ℕ)
    (hfit : stemFits C Q N p b (m+1)) (hperiod : m+1 < (C.side N p).val) :
    ∃ B : Slice.Brick a G (C.side N p), B.width=m+1 ∧ stem C Q N p=B.value b := by
  apply Slice.Time.selects (stem C Q N p) _ b hperiod (stemFits_local C Q b (m+1) hfit)
  unfold stem; exact continuous_finsetSum _ (fun x _ => elementary C Q x)

/-- V denotes the actual positive test in the smear, not a tacit translate
of another continuum test. The windows are modular site bounds on all token
footprints with nonzero test weight. No asymptotic or trace-class assumption. -/
theorem nativeDoubledSmearCycle (Q V : Table.PastTest C.book a)
    (makes : C.Makes) (hq : C.sufficient N Q.v) (hs : supported C Q p)
    (m l k r : ℕ)
    (hf : stemFits C Q N p 0 (m+1)) (hv : stemFits C V N p (k:Per (C.side N p)) (l+1))
    (hM : (m+1)+k+(l+1)+r=(C.side N p).val) :
    ∃ F H : Slice.Brick a G (C.side N p), F.width=m+1 ∧ H.width=l+1 ∧
      stem C Q N p=F.value 0 ∧ stem C V N p=H.value (k:Per (C.side N p)) ∧
      (partition G (C.side N p) (C.beta N p) : ℂ) *
        Order.smears C N p (tied Q.v V.v a) (withOther Q V) =
      TimeKernel.closed (Slice.trans (C.side N p) G a)
        (TimeKernel.op (F.pulse (C.beta N p)) ::
          (List.replicate k (Slice.heat a (C.beta N p)) ++
            H.pulse (C.beta N p) :: List.replicate r (Slice.heat a (C.beta N p)))) := by
  obtain ⟨F,hF,vF⟩ := stemFits_brick C Q 0 m hf (by omega)
  obtain ⟨H,hH,vH⟩ := stemFits_brick C V _ l hv (by omega)
  refine ⟨F,H,hF,hH,vF,vH,?_⟩
  rw [at_cut C Q V hq hs makes]
  unfold form; rw [vF,vH]
  simp_rw [mul_comm (H.value _ _)]
  exact Slice.Time.reflected_twoBrick_cycle (plane C N p a) rfl rfl F H k r (C.beta N p)
    (show F.width+k+H.width+r=(C.side N p).val from by rw [hF,hH]; exact hM)

end YM.Extraction.Banks
#print axioms YM.Extraction.Banks.stemFits_of_center_margins
#print axioms YM.Extraction.Banks.stemFits_local
#print axioms YM.Extraction.Banks.stemFits_brick
#print axioms YM.Extraction.Banks.nativeDoubledSmearCycle
