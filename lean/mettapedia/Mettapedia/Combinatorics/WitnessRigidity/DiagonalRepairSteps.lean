import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairQuantum

/-!
# An exact history must traverse the integer levels at bounded speed
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}
variable {k B h i j : ℕ}

abbrev State (n : ℕ) := (World n → ℝ) × (World n → ℝ)

def Accept (m : ℕ) (x : State n) :=
  Counts m x.1 ∧ Counts m x.2 ∧ ∃ a, Valid x.1 x.2 a

def cost (m : ℕ) (x y : State n) :=
  (m:ℝ) * movement x.1 x.2 y.1 y.2

def atLevel (m : ℕ) (x : State n) (i : ℕ) :=
  (m:ℝ) * level x.1 x.2 = i

def segment (n : ℕ) (t : ℝ) : State n := (keep n false t,keep n true t)

def Run (n k B h : ℕ) : Prop :=
  ∃ x : ℕ → State n, x 0 = segment n 0 ∧ x h = segment n (step n) ∧
    (∀ i, i ≤ h → Accept (entries n * k) (x i)) ∧
    (∀ i, i < h → cost (entries n * k) (x i) (x (i+1)) ≤ B)

variable {x y : State n}

theorem Accept.position (hn : 0 < n) (hx : Accept m x) : ∃ i, atLevel m x i := by
  obtain ⟨hr,hs,a,h⟩ := hx
  obtain ⟨z,hz⟩ := coefficient hr hs (index_shape h)
  have he : 0 ≤ z := by
    exact_mod_cast ((mul_nonneg (Nat.cast_nonneg m) (limits hn h (index_shape h)).1).trans_eq hz)
  exact ⟨z.toNat,by rw [atLevel,hz,← Int.cast_natCast,Int.toNat_of_nonneg he]⟩

theorem Accept.advance (hx : Accept m x) (hy : Accept m y)
    (hi : atLevel m x i) (hj : atLevel m y j) (hb : cost m x y ≤ B) :
    j ≤ i + B / (2 * denom n) := by
  obtain ⟨_,_,a,ha⟩ := hx
  obtain ⟨_,_,b,hb'⟩ := hy
  have hh := (mul_le_mul_of_nonneg_left (movement_lower (index_shape ha) (index_shape hb'))
    (Nat.cast_nonneg m)).trans hb
  rw [mul_left_comm] at hh
  have he : 2 * denom n * ((j:ℝ)-i) ≤ B := by
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hj,← hi,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [abs_sub_comm]
    exact le_abs_self _
  by_cases h : i ≤ j
  · rw [← Nat.cast_sub h] at he
    have hu : (j-i) * (2 * denom n) ≤ B := by rw [mul_comm]; exact_mod_cast he
    have ht := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (denom_pos n))).mpr hu
    omega
  exact (le_of_not_ge h).trans (Nat.le_add_right _ _)

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
