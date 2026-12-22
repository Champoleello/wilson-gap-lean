import OrderedThermal
import OSBandFromSigns
import YM.Extraction.Banks

noncomputable section
namespace YangMills.PurityGap.Packet5.NativeBudgetInterface
open MeasureTheory Filter Set YM YM.OS YM.Extraction YM.Extraction.Banks YM.Table.Pairing YM.EveryPhase
open YMAudit
open YangMills.PurityGap.Packet5.OrderedThermal YangMills.PurityGap.Packet5.OSBandFromSigns
open YangMills.PurityGap.NativeOSCutoff
open scoped Topology InnerProductSpace NNReal
set_option autoImplicit false
variable {G : Gauge} (C : Family G) {a : Axis}

def mean (A : Table.PastTest C.book a) (N p : ℕ) : ℂ :=
  Order.smears C N p A.v A.f

def gram (A : Table.PastTest C.book a) (N p : ℕ) : ℂ :=
  Order.smears C N p (tied A.v A.v a) (withOther A A)

def tableMean (S : Table C.book) (A : Table.PastTest C.book a) : ℂ :=
  A.f.applyTo (fun x => S.read x A.v)

def tableGram (S : Table C.book) (A : Table.PastTest C.book a) : ℂ :=
  (withOther A A).applyTo (fun x => S.read x (tied A.v A.v a))

def volumePeriod (p : ℕ) : ℝ := (C.S.period p).val

/-- Domain-specific, explicit numerical P1-4 intake. Its producer must use
the actual marked operator and the same z=Tr R^M bounded by physical (M°). -/
def FiniteBudget (f : Order) (A : Table.PastTest C.book a) (Δ : ℝ) : Prop :=
  f.late fun N p =>
    let m := mean C A N p
    let var := variance m (gram C A N p)
    ∃ c : ℂ, 0 ≤ c.re ∧ 0 ≤ var ∧ ‖m-c‖^2 ≤
      (Real.exp (-Δ*volumePeriod C p)/4096)*var

theorem sameMark_residual_limits (f : Order) (S : Table C.book) (O : f.Ordered C S)
    (A : Table.PastTest C.book a) {Δ : ℝ} (hd : 0 < Δ) :
    f.limits (fun p => suitable C.S p A.f ∧ suitable C.S p (withOther A A))
      (fun N p => thermalFactor Δ (volumePeriod C p) *
        Real.sqrt (variance (mean C A N p) (gram C A N p))) 0 :=
  residual_limits (variance_limits (O.reads A.n A.v A.f)
    (O.reads _ (tied A.v A.v a) (withOther A A))) (volumePeriod C)
      (tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop) hd

theorem tableMean_nonneg (f : Order) (S : Table C.book) (O : f.Ordered C S)
    (A : Table.PastTest C.book a) {Δ : ℝ} (hd : 0 < Δ) (hB : FiniteBudget C f A Δ) :
    0 ≤ (tableMean C S A).re := by
  refine mean_nonneg_of_marked_budget (m := mean C A) (g := gram C A)
    (mLim := tableMean C S A) (gLim := tableGram C S A) (O.reads A.n A.v A.f)
    (O.reads _ (tied A.v A.v a) (withOther A A))
    (volumePeriod C) (tendsto_natCast_atTop_atTop.comp C.S.period_strict.tendsto_atTop) hd ?_
  exact hB.mono fun _ hr => hr.mono fun _ ⟨_,hc,hv,h⟩ => thermal_sign hv hc h

/-- This consumer already yields the actual all-phase conclusion from two
explicit remaining mark inputs; it is not a claimed producer of those inputs. -/
theorem everyActorOpenBand_of_explicitBudget {S : Table C.book} {f : Order}
    (F : Spec.Final C f S) (L : Almanac F) {Δ : ℝ} (hd : 0 < Δ)
    (hmark : ∀ t : Table.PastTest C.book timeAxis, tsupport t.f ⊆ orderedWindow t.n →
      ∃ᶠ n in atTop, ∃ A : Table.PastTest C.book timeAxis,
        FiniteBudget C f A Δ ∧ tableMean C S A = rawStencil C S t Δ n) :
    ∀ i, (L.actors i).momentum.region (energyBand Δ) = 0 := by
  apply nativeActorBand_zero_of_nonselected F L Δ
  apply nativeOpenBand_of_rawSigns C S F.room.kernel F.α.room Δ
  intro t ht
  apply (hmark t ht).mono
  intro n ⟨A,hb,hA⟩
  have hh := tableMean_nonneg C f S F.room.ordered A hd hb
  rwa [hA] at hh

#print axioms sameMark_residual_limits
#print axioms tableMean_nonneg
#print axioms everyActorOpenBand_of_explicitBudget
end YangMills.PurityGap.Packet5.NativeBudgetInterface
