import CenterRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-! A cut intersects a straight winding loop once. If all three elementary
cut flips kept the same gauge orbit, the three holonomies based at the
origin would violate the matrix obstruction. No flatness is required. -/
noncomputable section
namespace YangMills.PurityGap.Center
set_option autoImplicit false
set_option maxHeartbeats 850000
abbrev Point (L : ℕ) := Fin 3 → ZMod L
abbrev Slice (G : Type*) (L : ℕ) := Point L × Fin 3 → G
abbrev Cut := Option (Fin 3)
variable {G : Type*} [Group G] {L : ℕ}

def orbit (A B : Slice G L) : Prop :=
  ∃ H : Point L → G, ∀ x j, A (x,j) = H x * B (x,j) * (H (x+Pi.single j 1))⁻¹

theorem flip_side {A B C : Slice G L} (h : orbit A B) (k : orbit A C) :
    orbit C B := by
  obtain ⟨H,h⟩ := h
  obtain ⟨K,k⟩ := k
  refine ⟨fun x => (K x)⁻¹ * H x,fun x i => ?_⟩
  have he := (k x i).symm.trans (h x i)
  calc
    _ = (K x)⁻¹ * (K x * C (x,i) * (K (x+Pi.single i 1))⁻¹) * K (x+Pi.single i 1) := by group
    _ = _ := by rw [he]; group

theorem orbit_trans {A B C : Slice G L} (h : orbit A B) (k : orbit B C) :
    orbit A C := by
  obtain ⟨H,h⟩ := h
  obtain ⟨K,k⟩ := k
  refine ⟨fun x => H x * K x,fun x i => ?_⟩
  rw [h,k]
  group

def mask (z : G) (s : Cut) (a : Point L × Fin 3) : G :=
  if s = some a.2 ∧ a.1 a.2 = 0 then z else 1

def flipped (z : G) (s : Cut) (A : Slice G L) : Slice G L := fun a => mask z s a * A a

theorem none_flip (z : G) (A : Slice G L) : flipped z none A = A := by
  funext a
  simp [flipped,mask]

theorem mask_perp (z : G) (s : Cut) (x : Point L) (i j : Fin 3) (hne : i ≠ j) :
    mask z s (x+Pi.single i 1,j) = mask z s (x,j) := by
  simp [mask,Pi.single_eq_of_ne hne.symm]

def along (j : Fin 3) (n : ℕ) : Point L := Pi.single j (n : ZMod L)

theorem along_succ (j : Fin 3) (n : ℕ) :
    along (L := L) j (n+1) = along j n + Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i; simp [along]
  · simp [along,Pi.single_eq_of_ne h]

def line (A : Slice G L) (j : Fin 3) : ℕ → G
  | 0 => 1
  | n+1 => line A j n * A (along j n,j)

theorem line_orbit {A B : Slice G L} (h : orbit A B) :
    ∃ r : G, ∀ j, line A j L = r * line B j L * r⁻¹ := by
  obtain ⟨H,h⟩ := h
  have aux (j : Fin 3) (n : ℕ) :
      line A j n = H 0 * line B j n * (H (along j n))⁻¹ := by
    induction n with
    | zero => simp [line,along]
    | succ n ih =>
      rw [line,ih,h,line,along_succ]
      group
  refine ⟨H 0,fun j => ?_⟩
  simpa only [show along (L := L) j L = 0 by simp [along]] using aux j L

variable [NeZero L]

theorem line_flip (A : Slice G L) (z : G) (i j : Fin 3) :
    line (flipped z (some i) A) j L = (if i = j then z else 1) * line A j L := by
  have aux (n : ℕ) (hn : 0 < n) (hl : n ≤ L) :
      line (flipped z (some i) A) j n = (if i = j then z else 1) * line A j n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n; simp [line,along,flipped,mask]
      have hne : (n : ZMod L) ≠ 0 := by
        intro he
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : n < L))
          ((ZMod.natCast_eq_zero_iff n L).mp he)
      rw [line,ih (by omega) (by omega),line,mul_assoc]
      simp [flipped,mask,along,hne]
  exact aux L (NeZero.pos L) le_rfl

theorem missing_cut (ρ : G →* Mat) (z : G) (hz : ρ z = -1) (A B : Slice G L) :
    ∃ s : Cut, ¬ orbit A (flipped z s B) := by
  by_contra! h
  have h0 : orbit A B := by simpa only [none_flip] using h none
  apply matrix_obstruction ρ z hz (fun j => line B j L)
  intro i
  obtain ⟨r,hr⟩ := line_orbit (flip_side h0 (h (some i)))
  exact ⟨r,fun j => (hr j).symm.trans (line_flip B z i j)⟩

#print axioms orbit_trans
#print axioms line_flip
#print axioms missing_cut
end YangMills.PurityGap.Center
