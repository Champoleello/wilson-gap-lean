import NativeBudgetInterface
import NativeSparseVacuumFromEquality

noncomputable section
namespace YangMills.PurityGap.Packet5.NativeMcircleBudget
open Filter Set MeasureTheory YMThermalHS
open YangMills.PurityGap.Packet4.PhysicalDiagonal YangMills.PurityGap.Packet4.MarkedGauge
open YM YM.Lattice YM.Extraction YM.Extraction.Banks YM.Table.Pairing YM.Slice.OpenConcat
open YangMills.PurityGap.Packet4.TopBridge YangMills.PurityGap.Packet4.OrderedWord
open YangMills.PurityGap.Packet5.NativeBudgetInterface YangMills.PurityGap.Packet5.OrderedThermal
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.Frobenius
attribute [local instance] YangMills.PurityGap.Packet4.OrderedWord.linkProb
  YangMills.PurityGap.Packet4.OrderedWord.linkLeft YangMills.PurityGap.Packet4.OrderedWord.linkRight
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {g : GaugeGroup} (C : Family g.core)

def rate (t₀ : ℝ) : ℝ := Real.log (63/32 : ℝ) / t₀

theorem rate_pos {t₀ : ℝ} (ht₀ : 0 < t₀) : 0 < rate t₀ :=
  div_pos (Real.log_pos (by norm_num)) ht₀

theorem beta_nonneg (H : C.Makes) (N p : ℕ) : 0 ≤ C.beta N p := by
  have band := (H.wilson.represents N p N le_rfl).band.1
  have pos := C.path.levels.fits.delayed N
  exact (div_nonneg (by linarith : 0 ≤ C.path.levels.clock.hatBeta N) (by norm_num)).trans band

/-- Literal short-period premise plus the fit needed by the RC2 thermal theorem. -/
def RowMcircle (t₀ : ℝ) (N p : ℕ) : Prop :=
  ∃ t : ℕ, McircleAt (wilsonFamily C) N p (t+2) ∧
    2*(aLength t).val ≤ (C.side N p).val ∧
    ((aLength t).val : ℝ) ≤ ((C.S.denominator N).val : ℝ)*t₀

theorem rowMcircle_of_along (f : YM.Extraction.Order) {t₀ : ℝ}
    (h : McircleAlong (wilsonFamily C) t₀) : f.late (RowMcircle C t₀) := by
  obtain ⟨_,p₀,hp⟩ := h
  have hv : Tendsto (volumePeriod C) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop
  filter_upwards [f.per.cofinal.eventually (eventually_ge_atTop p₀),
    (hv.comp f.per.cofinal).eventually (eventually_ge_atTop (2*t₀))]
    with k hk hV
  obtain ⟨N₀,hN₀⟩ := hp (f.per k) hk
  filter_upwards [f.mesh.cofinal.eventually (eventually_ge_atTop N₀)] with j hj
  obtain ⟨P,hP,hcap,hMc⟩ := hN₀ (f.mesh j) hj
  let t := P-2
  have ht : (aLength t).val = P := by dsimp [t,aLength]; omega
  change _ ≤ ((C.S.denominator (f.mesh j)).val : ℝ)*t₀ at hcap
  have hl : (2:ℝ)*(P:ℝ) ≤ (((C.side (f.mesh j) (f.per k)).val : ℝ)) := by
    change 2*t₀ ≤ (C.S.period (f.per k)).val at hV
    have H := mul_le_mul_of_nonneg_right hV (show 0 ≤ ((C.S.denominator (f.mesh j)).val:ℝ) by positivity)
    rw [show (((C.side (f.mesh j) (f.per k)).val : ℝ)) =
      ((C.S.period (f.per k)).val:ℝ)*((C.S.denominator (f.mesh j)).val:ℝ) by simp [Schedule.side]]
    calc
      _ ≤ 2 * (((C.S.denominator (f.mesh j)).val : ℝ)*t₀) :=
        mul_le_mul_of_nonneg_left hcap (by norm_num)
      _ = (2*t₀) * ((C.S.denominator (f.mesh j)).val : ℝ) := by ring
      _ ≤ _ := H
  exact ⟨t, by simpa only [show t+2=P from ht] using hMc, by rw [ht]; exact_mod_cast hl,
    by simpa only [ht] using hcap⟩

variable {a : Axis}

def nativeLambda (N p : ℕ) (hβ : 0 ≤ C.beta N p) : ℝ :=
  physicalLambda (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ 0

def sparseBrick (N p : ℕ) (B : Slice.Brick a g.core (C.side N p))
    (d n : ℕ) (Δ : ℝ) : Slice.Brick a g.core (C.side N p) :=
  let q := Real.exp (-Δ*(d:ℝ))
  let s := d*(C.S.denominator N).val
  stencil B (sparseDelay s n) ((n+2)*s) (sparseDelay_le s n)
    (fun j => (SparseStencil.weights q j : ℂ))

def SparseIdentity (N p : ℕ) (hβ : 0 ≤ C.beta N p) (B : Slice.Brick a g.core (C.side N p))
    (d n : ℕ) (Δ : ℝ) : Prop :=
  let q := Real.exp (-Δ*(d:ℝ))
  let s := d*(C.S.denominator N).val
  let lam := nativeLambda C N p hβ
  let R := normalizedClusterR C N p lam
  let X := normalizedClusterX C N p B lam
  normalizedClusterX C N p (sparseBrick C N p B d n Δ) lam =
    ∑ j : Fin 3, (SparseStencil.weights q j : ℂ) •
      (X.adjoint * R^(sparseDelay s n j) * X * R^((n+2)*s-sparseDelay s n j))

/-- Both premises refer to the identical padded brick, in the identical row. -/
def SparseRow (H : C.Makes) (A : Table.PastTest C.book a) (d n : ℕ) (Δ : ℝ)
    (N p : ℕ) : Prop :=
  let hβ := beta_nonneg C H N p
  ∃ B : Slice.Brick a g.core (C.side N p),
    ClusterReadout C N p A (sparseBrick C N p B d n Δ)
      (finiteBasis C N p hβ) (nativeLambda C N p hβ) ∧
    SparseIdentity C N p hβ B d n Δ

/-- Optional adapter: geometry and the native operator identity are input, not proved here. -/
theorem sparseRow_of_realized (H : C.Makes) (A : Table.PastTest C.book a) (d n : ℕ) (Δ : ℝ)
    (N p : ℕ) (B : Slice.Brick a g.core (C.side N p))
    (hq : C.sufficient N A.v) (hs : supported C A p)
    (hf : 2*(sparseBrick C N p B d n Δ).width+2 ≤ (C.side N p).val)
    (hr : stem C A N p = (sparseBrick C N p B d n Δ).value 0)
    (hi : SparseIdentity C N p (beta_nonneg C H N p) B d n Δ) :
    SparseRow C H A d n Δ N p := by
  let hβ := beta_nonneg C H N p
  have hp : 0 < nativeLambda C N p hβ := physicalLambda_zero_pos
    (L := (C.side N p).val) g.core.probHaar (C.beta N p) hβ
  exact ⟨B, assembledClusterReadout C N p A (sparseBrick C N p B d n Δ)
    (finiteBasis C N p hβ) (nativeLambda C N p hβ) hp H hq hs hf hr hβ, hi⟩

def vacuumMark (N p : ℕ) (hβ : 0 ≤ C.beta N p) (K : Slice.Brick a g.core (C.side N p)) : ℂ :=
  let b := finiteBasis C N p hβ
  let o := finiteGround C N p hβ
  ⟪b o, normalizedClusterX C N p K (nativeLambda C N p hβ) (b o)⟫_ℂ

theorem rowBudget (H : C.Makes) (A : Table.PastTest C.book a) (d n N p : ℕ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hMc : RowMcircle C t₀ N p)
    (B : Slice.Brick a g.core (C.side N p))
    (rd : let hβ := beta_nonneg C H N p
      ClusterReadout C N p A (sparseBrick C N p B d n (rate t₀))
        (finiteBasis C N p hβ) (nativeLambda C N p hβ))
    (hmark : SparseIdentity C N p (beta_nonneg C H N p) B d n (rate t₀)) :
    let c := vacuumMark C N p (beta_nonneg C H N p) (sparseBrick C N p B d n (rate t₀))
    let m := mean C A N p
    let v := variance m (gram C A N p)
    0 ≤ c.re ∧ 0 ≤ v ∧ ‖m-c‖^2 ≤
      (Real.exp (-(rate t₀)*volumePeriod C p)/4096)*v := by
  obtain ⟨t,hm,hlo,hcut⟩ := hMc
  let hβ := beta_nonneg C H N p
  let M := (C.side N p).val
  let lam := nativeLambda C N p hβ
  let b := finiteBasis C N p hβ
  let o := finiteGround C N p hβ
  let R := normalizedClusterR C N p lam
  let K := sparseBrick C N p B d n (rate t₀)
  let X := normalizedClusterX C N p K lam
  let z := (diagTrace b (R^M)).re
  have hfit : 2*K.width+2 ≤ M := rd.fit
  have hM : 2 ≤ M := by omega
  have hz : z = rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar / lam^M :=
    (eq_div_iff (pow_ne_zero _ rd.pos.ne')).2 ((mul_comm _ _).trans rd.partition.symm)
  let s := M-2
  have hside : aLength s = C.side N p := by
    apply Subtype.ext; change s+2=M; dsimp only [s]; omega
  have ht := physicalThermal C N p hβ s t hside hm hlo t₀ ht₀ hcut
  change rectangularWilsonPartition g M M (C.beta N p) g.core.probHaar / lam^M - 1 ≤
    Real.exp (-(rate t₀)*volumePeriod C p)/4096 at ht
  rw [← hz] at ht
  have hsign : 0 ≤ (vacuumMark C N p hβ K).re :=
    finiteSparseVacuumOfTrace C N p hβ B hM d n (rate t₀) (rate_pos ht₀).le ht hmark
  obtain ⟨_,_,he,hr,ho,hq'⟩ := finiteSpectrum C N p hβ
  have hvar : 0 ≤ variance (mean C A N p) (gram C A N p) := by
    unfold variance mean gram
    rw [rd.mean, rd.gram, Complex.div_ofReal_re]
    exact sub_nonneg.mpr (operatorVariance b R X _ he hr hq' M K.width hfit)
  have hpj := nativeClusterProjection C N p A K b o lam rd _ he hr ho hq'
  exact ⟨hsign,hvar,hpj.trans (mul_le_mul_of_nonneg_right ht hvar)⟩

theorem finiteBudget_of_rowMcircle (f : YM.Extraction.Order) (H : C.Makes) (A : Table.PastTest C.book a)
    (d n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (hMc : f.late (RowMcircle C t₀))
    (hRow : f.late (SparseRow C H A d n (rate t₀))) :
    FiniteBudget C f A (rate t₀) := by
  filter_upwards [hMc,hRow] with k hk hr
  filter_upwards [hk,hr] with j hj hR
  obtain ⟨B,rd,hmark⟩ := hR
  have hB := rowBudget C H A d n (f.mesh j) (f.per k) ht₀ hj B rd hmark
  exact ⟨vacuumMark C (f.mesh j) (f.per k) (beta_nonneg C H (f.mesh j) (f.per k))
    (sparseBrick C (f.mesh j) (f.per k) B d n (rate t₀)),hB⟩

/-- A direct producer of the already audited exact consumer type. -/
theorem finiteBudget_of_mcircleAlong (f : YM.Extraction.Order) (H : C.Makes) (A : Table.PastTest C.book a)
    (d n : ℕ) {t₀ : ℝ} (hMc : McircleAlong (wilsonFamily C) t₀)
    (hRow : f.late (SparseRow C H A d n (rate t₀))) :
    FiniteBudget C f A (rate t₀) :=
  finiteBudget_of_rowMcircle C f H A d n hMc.1 (rowMcircle_of_along C f hMc) hRow

#print axioms rate_pos
#print axioms beta_nonneg
#print axioms rowMcircle_of_along
#print axioms sparseRow_of_realized
#print axioms rowBudget
#print axioms finiteBudget_of_rowMcircle
#print axioms finiteBudget_of_mcircleAlong
end YangMills.PurityGap.Packet5.NativeMcircleBudget
