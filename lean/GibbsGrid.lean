import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite grid for a difference of two free energies. The proof uses
supporting lines, without differentiating a parameter-dependent integral. -/
noncomputable section
namespace YangMills.PurityGap.Gibbs
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- F = log Z and U is the mean of the action multiplying beta. -/
structure Law (F U : ℝ → ℝ) : Prop where
  start : F 0 = 0
  tangent : ∀ a b, (a-b) * U a ≤ F b - F a

def sample (V : ℝ → ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, V ((i:ℝ)*h)

theorem Law.grid {F U : ℝ → ℝ} (H : Law F U) (h : ℝ) (n : ℕ) :
    -(h * sample U h n) ≤ F (n*h) ∧
    F (n*h) ≤ h * (U 0 - U (n*h) - sample U h n) := by
  induction n with
  | zero => simp [sample,H.start]
  | succ n ih =>
    have e : sample U h (n+1) = sample U h n + U (n*h) := Finset.sum_range_succ _ _
    have hl := H.tangent (n*h) ((↑n+1)*h)
    have hu := H.tangent ((↑n+1)*h) (n*h)
    rw [e,Nat.cast_succ]
    constructor
    · linarith only [ih.1,hl]
    · linarith only [ih.2,hu]

/-- At every left endpoint the same coupling occurs in the two expectations.
The second time interval is twice as long as the first. -/
def balance (U V : ℝ → ℝ) (h : ℝ) (n : ℕ) : ℝ :=
  sample (fun x => V x - 2*U x) h n

def upper (U V : ℝ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (β / n) * (balance U V (β/n) n + 2*(U 0 - U β))

def lower (U V : ℝ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (β / n) * (balance U V (β/n) n - (V 0 - V β))

def totalDrop (U V : ℝ → ℝ) (β : ℝ) : ℝ :=
  V 0 - V β + 2*(U 0 - U β)

theorem width (U V : ℝ → ℝ) (β : ℝ) (n : ℕ) :
    upper U V β n - lower U V β n = β * totalDrop U V β / n := by
  unfold upper lower totalDrop
  ring

variable {F G U V : ℝ → ℝ}

theorem bracket (H : Law F U) (K : Law G V) (β : ℝ) (n : ℕ) (hn : 0 < n) :
    lower U V β n ≤ 2*F β - G β ∧ 2*F β - G β ≤ upper U V β n := by
  have he : (n:ℝ) * (β/n) = β := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hf := H.grid (β/n) n
  have hg := K.grid (β/n) n
  rw [he] at hf hg
  have hb : balance U V (β/n) n = sample V (β/n) n - 2 * sample U (β/n) n := by
    unfold balance sample
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  unfold upper lower
  rw [hb]
  constructor
  · linarith only [hf.1,hg.2]
  · linarith only [hf.2,hg.1]

theorem precision (U V : ℝ → ℝ) (β : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ upper U V β n - lower U V β n < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (β * totalDrop U V β / ε)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  rw [width,div_lt_iff₀ (by positivity)]
  have he' := (div_lt_iff₀ he).mp hm
  push_cast
  linarith only [he', he]

theorem upper_iff (H : Law F U) (K : Law G V) (β s : ℝ) :
    2*F β - G β < s ↔ ∃ n : ℕ, 0 < n ∧ upper U V β n < s := by
  constructor
  · intro hs
    obtain ⟨n,hn,hh⟩ := precision U V β (sub_pos.mpr hs)
    exact ⟨n,hn,by linarith only [hh,(bracket H K β n hn).1]⟩
  · rintro ⟨n,hn,hh⟩
    exact lt_of_le_of_lt (bracket H K β n hn).2 hh

theorem lower_iff (H : Law F U) (K : Law G V) (β s : ℝ) :
    s < 2*F β - G β ↔ ∃ n : ℕ, 0 < n ∧ s < lower U V β n := by
  constructor
  · intro hs
    obtain ⟨n,hn,hh⟩ := precision U V β (sub_pos.mpr hs)
    exact ⟨n,hn,by linarith only [hh,(bracket H K β n hn).2]⟩
  · rintro ⟨n,hn,hh⟩
    exact lt_of_lt_of_le hh (bracket H K β n hn).1

/-- An interval enclosure for the raw sum and for the endpoint difference
can be used directly. Only upper bounds are needed when beta is nonnegative. -/
theorem certified (H : Law F U) (K : Law G V) {β a b s : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 0 < n) (hu : balance U V (β/n) n ≤ a)
    (hd : U 0 - U β ≤ b) (h : β*(a+2*b) ≤ n*s) : 2*F β - G β ≤ s := by
  apply (bracket H K β n hn).2.trans
  apply (mul_le_mul_of_nonneg_left (show balance U V (β/n) n + 2*(U 0 - U β) ≤ a + 2*b by
    linarith only [hu,hd]) (div_nonneg hβ (Nat.cast_nonneg n))).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast hn),mul_comm s]
  exact h

#print axioms Law.grid
#print axioms width
#print axioms bracket
#print axioms precision
#print axioms upper_iff
#print axioms lower_iff
#print axioms certified
end YangMills.PurityGap.Gibbs
