import CoverExactBase
import CoverFiniteGeometry
import NamedMeanOnly

noncomputable section
namespace YM.Extraction.CoverCutover
open Set Filter Function Lattice ComposedMark PeriodicCut Banks
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option Elab.async false
variable {G : Gauge} (C : Family G) {a : Axis}

theorem fixed_tests_fit_late (f : Order) (Q : Table.PastTest C.book a) (L d n : ℕ) :
    ∀ᶠ k : ℕ in atTop, Fits C Q (f.per k) L d n := by
  filter_upwards [f.per.cofinal.eventually (reading C.S Q.f),
    eventually_all.mpr (fun j : Fin 3 => f.per.cofinal.eventually (reading C.S (delayed Q (delays d n j)).f)),
    eventually_all.mpr (fun j : Fin 3 => f.per.cofinal.eventually (reading C.S (rawTest Q (delays d n j)))),
    eventually_all.mpr (fun j : Fin 3 => f.per.cofinal.eventually (reading C.S (fixedPair Q L (delays d n j))))] with _ hq hd hr hs
  exact ⟨hq,hd,hr,hs⟩

/-- The compact closed support of each fixed test chooses one physical
integer cap, before the sparse index, the period, or the mesh. -/
theorem exists_integer_cap (Q : Table.PastTest C.book a) : ∃ L : ℕ, 0 < L ∧ strictCap Q L := by
  obtain ⟨p,hp⟩ := (reading C.S Q.f).exists
  let L := (C.S.period p).val
  refine ⟨L,(C.S.period p).property,?_⟩
  intro x hx i
  have hh := (hp hx i a).2
  have hL : (0:ℝ) < L := by exact_mod_cast (C.S.period p).property
  change x i a < (L:ℝ)/2 at hh
  linarith

/-- Data for a single row of the literal marked readout.  The outer cutoff
hypotheses do not include any thermodynamic estimate or comparison of two
periodic Wilson partition functions. -/
def Row (Q : Table.PastTest C.book a) (N p L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (B : Slice.Brick a G (C.side N p)) : Prop :=
  Fits C Q p L d n ∧ C.sufficient N Q.v ∧ C.sufficient N (K Q L d n q hL).v ∧
  B.width = steps C N L ∧ stem C Q N p = B.value 0 ∧
  (2*(actualBrick C N p d n q B).width+2 ≤ (C.side N p).val) ∧
  (∃ t : ℕ, 2*(actualBrick C N p d n q B).width+(t+2)=(C.side N p).val) ∧
  stem C (K Q L d n q hL) N p = (actualBrick C N p d n q B).value 0 ∧
  0 ≤ C.beta N p

theorem cover_stages_late (f : Order) (Q : Table.PastTest C.book a)
    (L d n : ℕ) (q : ℝ) (hLp : 0 < L) (hL : strictCap Q L) (H : C.Makes) :
    f.late fun N p => ∃ B : Slice.Brick a G (C.side N p), Row C Q N p L d n q hL B := by
  have periods : Tendsto (fun k => (C.S.period (f.per k)).val) atTop atTop :=
    C.S.period_strict.tendsto_atTop.comp f.per.cofinal
  unfold Order.late
  filter_upwards [fixed_tests_fit_late C f Q L d n,
    periods.eventually (eventually_gt_atTop (2*(2*L+delays d n 2)))] with k hf hk
  let p := f.per k
  have hsmall : (L:ℝ) < (C.S.period p).val := by
    have H' : L < (C.S.period p).val := by
      change 2*(2*L+delays d n 2) < (C.S.period p).val at hk
      omega
    exact_mod_cast H'
  have ref (A : Table.PastTest C.book a) : ∀ᶠ j : ℕ in atTop, C.sufficient (f.mesh j) A.v :=
    eventually_all.mpr fun i => f.mesh.cofinal.eventually (eventually_ge_atTop (C.ref (A.v i).1))
  have den : Tendsto (fun j => (C.S.denominator (f.mesh j)).val) atTop atTop :=
    C.S.den_strict.tendsto_atTop.comp f.mesh.cofinal
  filter_upwards [exact_base_brick C f p L Q hLp hsmall hL,den.eventually (eventually_ge_atTop 2),
    ref Q,ref (K Q L d n q hL)] with j hB hw hQ hK
  obtain ⟨B,hB,hvalue⟩ := hB
  let N := f.mesh j
  have band := (H.wilson.represents N p N le_rfl).band.1
  have pos := C.path.levels.fits.delayed N
  have hβ : 0 ≤ C.beta N p :=
    le_trans (div_nonneg (by linarith : 0 ≤ C.path.levels.clock.hatBeta N) (by norm_num)) band
  have hw' : B.width = steps C N L := hB
  obtain ⟨hEq,hExt,hx⟩ := pointwise_mark_and_fit C N p L d n q Q hL H hQ
    hf.base hf.delayed hf.raw hf.pushed B hw' hvalue hw hk
  exact ⟨B,hf,hQ,hK,hw',hvalue,hExt,hx,hEq,hβ⟩

/-- Extensional whole-mark equality instantiated on a row of the producer,
not a new transfer algebra argument. -/
theorem row_actual_mark (Q : Table.PastTest C.book a) (N p L d n : ℕ) (q : ℝ)
    (hL : strictCap Q L) (B : Slice.Brick a G (C.side N p))
    (Hr : Row C Q N p L d n q hL B) :
    stem C (K Q L d n q hL) N p = (actualBrick C N p d n q B).value 0 := by
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := Hr
  exact he

end YM.Extraction.CoverCutover
#print axioms YM.Extraction.CoverCutover.cover_stages_late
#print axioms YM.Extraction.CoverCutover.row_actual_mark
#print axioms YM.Extraction.CoverCutover.exists_integer_cap
#print axioms YM.Extraction.CoverCutover.fixed_tests_fit_late
