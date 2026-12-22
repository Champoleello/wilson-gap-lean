import YM.EveryPhase.Projection
import YM.Work.B14
-- Private integration candidate. Code below this header is an excerpt of the
-- project supplement (see docs/PROVENANCE-SOURCE.md); no pin sources vendored.
/-! Genuine Bochner OS smears with the primary positive-time cluster tests. -/
set_option autoImplicit false
noncomputable section
namespace YMAudit
open YM
open EveryPhase Boundary OS Org Word Table Table.Pairing Next.BOUNDARY Spec Spectral
open Set Filter MeasureTheory Function
open scoped Topology InnerProductSpace NNReal ContDiff
variable {G : Gauge} {R : Register G} {T : Table R} (V : Chamber T timeAxis) {n : ℕ}

def orderedWindow (n : ℕ) : Set (Points n) :=
  {x | single x timeAxis ∧ StrictMono (fun i => YM.time (x i))}

theorem orderedWindow_open (n : ℕ) : IsOpen (orderedWindow n) := by
  apply isOpen_iff_mem_nhds.mpr; intro x hx
  obtain ⟨⟨hc,ha⟩,hm⟩ := hx
  have ht (i : Fin n) : Continuous (fun x : Points n => YM.time (x i)) :=
    Mink.clock_cont.comp (by fun_prop)
  have he : ∀ᶠ y : Points n in 𝓝 x, ∀ i, 0 < YM.time (y i) :=
    eventually_all.mpr fun i => (ht i).continuousAt.preimage_mem_nhds (lt_mem_nhds (ha i))
  have hs : ∀ᶠ y : Points n in 𝓝 x, StrictMono (fun i => YM.time (y i)) := by
    have hu : ∀ᶠ y : Points n in 𝓝 x, ∀ i j : Fin n, i<j → YM.time (y i)<YM.time (y j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hj =>
        (isOpen_lt (ht i) (ht j)).mem_nhds (hm hj)
    exact hu.mono fun _ hy _ _ h => hy _ _ h
  filter_upwards [(conf_open n).mem_nhds hc, he, hs] with y h1 h2 h3
  exact ⟨⟨h1,h2⟩,h3⟩

def plantOn (v : Fin n → R.Token) (x : Points n) : V.H := open scoped Classical in
  if h : single x timeAxis then V.GNS.plant ⟨realize v x,living v h⟩ else 0

lemma plantOn_continuous (hs : T.Symmetric) (ht : T.Smooth) (v : Fin n → R.Token) :
    ContinuousOn (plantOn V v) (orderedWindow n) := by
  apply continuousOn_iff_continuous_restrict.mpr
  let d : Caps n := fun i => (v i).1
  let F (x : orderedWindow n) : Work.B14.Address R timeAxis d :=
    (⟨x.val,x.property.1⟩, fun i => (v i).2)
  have hF : Continuous F :=
    (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  apply ((Work.B14.plant_cont V.GNS hs ht d).comp hF).congr
  intro x
  simp only [Set.restrict_apply,plantOn,dif_pos x.property.1]
  rfl

def smear (t : PastTest R timeAxis) : V.H := ∫ x, t.f x • plantOn V t.v x

end YMAudit
