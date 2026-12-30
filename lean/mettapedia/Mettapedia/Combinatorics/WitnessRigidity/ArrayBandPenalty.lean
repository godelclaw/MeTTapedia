import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandResidue

/-!
# A linear bound for the cost at every band density
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}


def fee (x : ℝ) := (√2 - √(1+x))^2

theorem fee_pos (x : ℝ) : 0 ≤ fee x := sq_nonneg _

theorem fee_line (hx : 0 ≤ x) (y z : ℝ) :
    2*y*z ≤ ((1+x)*y + fee x*z)*(y+z) := by
  have he : ((1+x)*y + fee x*z)*(y+z) =
      2*y*z + (√(1+x)*(y+z)-√2*z)^2 := by
    unfold fee
    linear_combination
      z*y * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2) -
      (y*(y+z)) * Real.sq_sqrt (by linarith : 0 ≤ 1+x)
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fee_price (hx : 0 ≤ x) (hb : 0 < b) (hu : 0 < u) (n : ℕ) :
    (price b u n:ℝ)*u ≤ (1+x)*n + fee x*((b:ℝ)^2*u) + u := by
  have hh : (price b u n:ℝ)*((b:ℝ)^2*u+n) ≤ 2*(n:ℝ)*b^2+((b:ℝ)^2*u+n) :=
    by exact_mod_cast price_upper b u n
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)+(b:ℝ)^2*u by positivity)
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (u:ℝ) from Nat.cast_nonneg _),
    fee_line hx n ((b:ℝ)^2*u)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
