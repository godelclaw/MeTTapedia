import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandFrequent
import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorEscape

/-!
# One-incidence levels and their exact integer cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}

variable {G H : Finset I} {z : I → ℕ}


def points (b h e : ℕ) := e-(cut b h+1)

def level (b w z : ℕ) := b-1-z/(2*b*w)

theorem level_small (hb : 0 < b) (w z : ℕ) : level b w z < b := by
  exact (Nat.sub_le ..).trans_lt (show b-1 < b by omega)

theorem level_anti (hh : s ≤ t) (b w : ℕ) : level b w t ≤ level b w s :=
  Nat.sub_le_sub_left (Nat.div_le_div_right hh) _

theorem label_eq (he : 0 < e) (hs : level b w s = e) (ht : level b w t = e)
    (hh : s % (2*b*w) = t % (2*b*w)) : s = t := by
  have hd : s/(2*b*w) = t/(2*b*w) := by unfold level at *; omega
  rw [← Nat.mod_add_div s (2*b*w),hh,hd,Nat.mod_add_div]

theorem step_room (hh : 0 < points b h e) :
    2*points b h e + 1 = step b h e := by
  have he : e-cut b h = points b h e + 1 := by unfold points at *; omega
  unfold step demand
  rw [he,show prior b h e = points b h e ^2 from rfl]
  exact (Nat.sub_eq_of_eq_add (by ring)).symm

theorem points_lower (hb : 0 < b) (w h z : ℕ) :
    2*w*b ≤ 2*w*points b h (level b w z) + (2*w*cut b h+4*w) + z/b := by
  have hh : b ≤ points b h (level b w z) + cut b h + 2 + z/(2*b*w) := by
    unfold points level
    omega
  have ht : 2*w*(z/(2*b*w)) ≤ z/b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    linarith [Nat.div_mul_le_self z (2*b*w)]
  linarith [Nat.mul_le_mul_left (2*w) hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
