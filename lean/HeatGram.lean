import SmearedOS

set_option autoImplicit false
noncomputable section
namespace YMAudit
open YM
open EveryPhase Boundary OS Org Word Table Table.Pairing Next.BOUNDARY Spec Spectral
open Set Filter MeasureTheory Function
open scoped Topology InnerProductSpace NNReal ContDiff ComplexConjugate
variable {G : Gauge} {R : Register G} {T : Table R} (V : Chamber T timeAxis)

def weightedPlant (t : PastTest R timeAxis) (x : Points t.n) : V.H := t.f x • plantOn V t.v x

theorem weighted_integrable (hs : T.Symmetric) (ht : T.Smooth) (t : PastTest R timeAxis)
    (hord : tsupport t.f ⊆ orderedWindow t.n) : Integrable (weightedPlant V t) := by
  have hc : Continuous (weightedPlant V t) := by
    apply continuous_iff_continuousAt.mpr; intro x
    by_cases h : x ∈ orderedWindow t.n
    · exact t.f.continuous.continuousAt.smul
        (((plantOn_continuous V hs ht t.v) x h).continuousAt ((orderedWindow_open t.n).mem_nhds h))
    have hN : ∀ᶠ y in 𝓝 x, y ∉ tsupport t.f := (isClosed_tsupport _).isOpen_compl.mem_nhds
      (show x ∉ tsupport t.f from fun hx => h (hord hx))
    apply (show ContinuousAt (fun _ : Points t.n => (0 : V.H)) x from continuousAt_const).congr
    filter_upwards [hN] with y hy
    simp [weightedPlant,image_eq_zero_of_notMem_tsupport hy]
  exact hc.integrable_of_hasCompactSupport t.f.hasCompactSupport.smul_right

def shiftKernel (T : Table R) (s : ℝ≥0) (u v : PastTest R timeAxis)
    (z : Points u.n × Points v.n) : ℂ :=
  conj (u.f z.1) * v.f z.2 * T.gram timeAxis (realize u.v z.1)
    (carry (realize v.v z.2) ((s:ℝ) • basis timeAxis))

theorem point_heat (s : ℝ≥0) (u v : PastTest R timeAxis) (x : Points u.n) (y : Points v.n) :
    inner ℂ (weightedPlant V u x) (V.flow.E s (weightedPlant V v y)) = shiftKernel T s u v (x,y) := by
  by_cases hx : x ∈ tsupport u.f
  swap; simp [weightedPlant,shiftKernel,image_eq_zero_of_notMem_tsupport hx]
  by_cases hy : y ∈ tsupport v.f
  swap; simp [weightedPlant,shiftKernel,image_eq_zero_of_notMem_tsupport hy]
  have hu := stays u hx
  have hv := stays v hy
  let a : Future R timeAxis := ⟨realize u.v x,living _ hu⟩
  let b : Future R timeAxis := ⟨realize v.v y,living _ hv⟩
  change inner ℂ (_ • plantOn V u.v x) ((V.flow.E s) (_ • plantOn V v.v y)) = _
  rw [map_smul,inner_smul_left,inner_smul_right]
  simp only [plantOn,dif_pos hu,dif_pos hv]
  change conj (u.f x) * ((v.f y) * inner ℂ (V.GNS.plant a) ((V.flow.E s) (V.GNS.plant b))) = _
  rw [← V.atBirth, V.GNS.measure]
  exact (mul_assoc ..).symm

theorem heatGram (hs : T.Symmetric) (ht : T.Smooth) (s : ℝ≥0) (u v : PastTest R timeAxis)
    (hu : tsupport u.f ⊆ orderedWindow u.n) (hv : tsupport v.f ⊆ orderedWindow v.n) :
    inner ℂ (smear V u) (V.flow.E s (smear V v)) =
      ∫ z, shiftKernel T s u v z ∂volume.prod volume := by
  let f := weightedPlant V u
  let g (y : Points v.n) := V.flow.E s (weightedPlant V v y)
  have hf : Integrable f := weighted_integrable V hs ht u hu
  have hg : Integrable g := (V.flow.E s).integrable_comp (weighted_integrable V hs ht v hv)
  have hj : Integrable (fun z : Points u.n × Points v.n => inner ℂ (f z.1) (g z.2)) (volume.prod volume) :=
    Integrable.op_fst_snd (op := inner ℂ) (continuous_fst.inner continuous_snd)
        ⟨1,fun x y => by simpa using norm_inner_le_norm x y⟩ hf hg
  have he : V.flow.E s (smear V v) = ∫ y, g y :=
    ((V.flow.E s).integral_comp_comm (weighted_integrable V hs ht v hv)).symm
  rw [he]; change inner ℂ (∫ x, f x) (∫ y, g y) = _
  calc
    _ = ∫ x, ∫ y, inner ℂ (f x) (g y) := by
      rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
      apply integral_congr_ae; filter_upwards with x
      rw [inner_conj_symm, integral_inner hg]
    _ = ∫ z, inner ℂ (f z.1) (g z.2) ∂volume.prod volume := (integral_prod _ hj).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun z => point_heat V s u v z.1 z.2)

def oneRead (T : Table R) (t : PastTest R timeAxis) : ℂ :=
  ∫ x, t.f x * T.expect (realize t.v x)

theorem oneRead_vacuum (hs : T.Symmetric) (ht : T.Smooth) (t : PastTest R timeAxis)
    (h : tsupport t.f ⊆ orderedWindow t.n) : inner ℂ V.omega (smear V t) = oneRead T t := by
  change inner ℂ V.omega (∫ x, weightedPlant V t x) = _
  rw [← integral_inner (weighted_integrable V hs ht t h)]
  apply integral_congr_ae; filter_upwards with x
  by_cases hx : x ∈ tsupport t.f
  · rw [weightedPlant,inner_smul_right,plantOn,dif_pos (stays t hx),Chamber.omega,V.GNS.measure]
    rfl
  · simp [weightedPlant,image_eq_zero_of_notMem_tsupport hx]

/-- Exactly the vacuum-connected heat pairing and its reflected shifted Gram read;
this is subtraction of the vacuum *line*, independent of ground uniqueness. -/
theorem connected_heatGram (hs : T.Symmetric) (ht : T.Smooth) (s : ℝ≥0) (u v : PastTest R timeAxis)
    (hu : tsupport u.f ⊆ orderedWindow u.n) (hv : tsupport v.f ⊆ orderedWindow v.n) :
    inner ℂ (smear V u) (V.flow.E s (smear V v)) -
        conj (inner ℂ V.omega (smear V u)) * inner ℂ V.omega (smear V v) =
      (∫ z, shiftKernel T s u v z ∂volume.prod volume) - conj (oneRead T u) * oneRead T v := by
  rw [heatGram V hs ht s u v hu hv,oneRead_vacuum V hs ht u hu,oneRead_vacuum V hs ht v hv]

end YMAudit
#print axioms YMAudit.point_heat
#print axioms YMAudit.heatGram
#print axioms YMAudit.oneRead_vacuum
#print axioms YMAudit.connected_heatGram
