import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorMain

/-!
# A simultaneous choice of the number of copies and local cap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


def alphabet (b : ℕ) := b^2+b

def cells (b : ℕ) := (alphabet b)^(b^3)

def copies (b s : ℕ) := (b+14)*b^3*s

def unitSize (b : ℕ) := b^4*cells b

def scaleW (b s : ℕ) := b^2*cells b*s

theorem copies_count (b s : ℕ) :
    (alphabet b)^(b^3)*copies b s = (b+14)*b*scaleW b s := by
  unfold copies scaleW cells
  ring

theorem scale_eq (b s : ℕ) : unitSize b*s = b^2*scaleW b s := by
  unfold unitSize scaleW
  ring

theorem slots (hb : 6 ≤ b) (s : ℕ) :
    Slots b (b^3) (alphabet b) (copies b s) (scaleW b s) := by
  intro h hh hd
  have hm : b*(b+1)^3*s ≤ copies b s := by
    unfold copies
    apply Nat.mul_le_mul_right
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
    linarith [Nat.zero_le (z^3),Nat.zero_le (z^2),Nat.zero_le z]
  have hl := Nat.mul_le_mul_right (cells b) hm
  change _ ≤ copies b s*cells b*b^(2*(h-1))
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  unfold scaleW alphabet
  have he : h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases he with rfl|rfl|rfl <;> norm_num <;>
    linarith [Nat.zero_le (s*cells b*b^5),Nat.zero_le (s*cells b*b^4),
      Nat.zero_le (s*cells b*b^3),Nat.zero_le (s*cells b*b^2),Nat.zero_le (s*cells b*b),
      Nat.zero_le (s*cells b*b^6)]

theorem cells_pos (hb : 0 < b) : 0 < cells b := by
  unfold cells alphabet
  positivity

theorem unit_pos (hb : 0 < b) : 0 < unitSize b := Nat.mul_pos (pow_pos hb _) (cells_pos hb)

theorem scale_large (hb : 6 ≤ b) (hs : 0 < s) :
    0 < scaleW b s ∧ 2*b+1 ≤ scaleW b s ∧ s ≤ scaleW b s := by
  have hc := cells_pos (show 0 < b by omega)
  have he : b^2 ≤ scaleW b s :=
    (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_right _ hs)
  have hg : 0 < b^2*cells b := by positivity
  exact ⟨lt_of_lt_of_le (by positivity) he,le_trans (by nlinarith) he,
    Nat.le_mul_of_pos_left _ hg⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
