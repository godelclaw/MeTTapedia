import Mettapedia.Combinatorics.WitnessRigidity.JointTestPrices

/-!
# Two constant interior masses

The larger one pays for simultaneous improvements after the removal of
any one test. Both fit under the same row and column limits.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

namespace Half
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {π : Option X × Option Y → ℝ}

variable (X Y)

theorem base_pos : 0 < base X Y := add_pos (atom_pos X) (atom_pos Y)

theorem atom_le_half : atom X ≤ 1/2 := by
  obtain ⟨a⟩ := ‹Nonempty X›
  rw [← sum_atom X]
  exact single_le_sum (f := fun _ => atom X) (fun _ _ => (atom_pos X).le) (mem_univ a)

theorem base_le_one : base X Y ≤ 1 := by
  unfold base
  linarith [atom_le_half X,atom_le_half Y]

theorem width_pos : (0 : ℝ) < Fintype.card (X × Y) := by
  exact_mod_cast Fintype.card_pos

def mass (X Y : Type*) [Fintype X] [Fintype Y] :=
  base X Y / (2 * ((Fintype.card (X × Y) : ℝ) + 1))

def raised (X Y : Type*) [Fintype X] [Fintype Y] :=
  base X Y / (2 * (Fintype.card (X × Y) : ℝ))

theorem mass_pos : 0 < mass X Y := div_pos (base_pos X Y) (by positivity)

theorem mass_lt : mass X Y < raised X Y :=
  div_lt_div_of_pos_left (base_pos X Y) (mul_pos two_pos (width_pos X Y)) (by linarith)

theorem raised_bound : raised X Y ≤ atom (X × Y) :=
  div_le_div_of_nonneg_right (base_le_one X Y) (mul_pos two_pos (width_pos X Y)).le

variable {X Y}

theorem fit {a : X × Y → ℝ} (hn : ∀ z, 0 ≤ a z) (hu : ∀ z, a z ≤ raised X Y) :
    Joint (half X) (half Y) (fill a) := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hy : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb (z : X × Y) := (hu z).trans (raised_bound X Y)
  apply fill_joint hn
  · intro x
    refine (sum_le_sum (s := univ) (fun y _ => hb (x,y))).trans ?_
    simp [atom]
    field_simp
    exact le_rfl
  · intro y
    refine (sum_le_sum (s := univ) (fun x _ => hb (x,y))).trans ?_
    simp [atom]
    field_simp
    exact le_rfl

end Half

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
