import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandAggregate

/-!
# An exact telescoping bound for the cost above the linear term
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


def potential (x : ℝ) := 2*x^2+x^4/2-4*√2*x^3/3

def primitive (x : ℝ) := potential (√(1+x))

def area := (8*√2-11)/6

theorem area_eq : primitive 1 - primitive 0 = area := by
  unfold primitive potential area
  rw [one_add_one_eq_two,add_zero,Real.sqrt_one]
  linear_combination (1/3 - 5*(√(2:ℝ))^2/6) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem potential_gap (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ √2) :
    (y^2-x^2)*(√2-y)^2 ≤ potential y - potential x := by
  have hh : 0 ≤ (y-x)*(y+3*x) + 4*(√2-y)*(y+2*x) := by
    have := sub_nonneg.mpr hxy
    have := sub_nonneg.mpr hy
    have : 0 ≤ y := hx.trans hxy
    positivity
  have he : potential y - potential x - (y^2-x^2)*(√2-y)^2 =
      (y-x)^2*((y-x)*(y+3*x) + 4*(√2-y)*(y+2*x))/6 := by
    unfold potential
    linear_combination (x^2-y^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem primitive_step (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y-x)*fee y ≤ primitive y - primitive x := by
  have hh := potential_gap (Real.sqrt_nonneg (1+x))
    (Real.sqrt_le_sqrt (show 1+x ≤ 1+y by linarith))
    (Real.sqrt_le_sqrt (by linarith))
  rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith),add_sub_add_left_eq_sub] at hh
  exact hh

theorem primitive_le (hx : 0 ≤ x) (hh : x ≤ 1) : primitive x ≤ primitive 1 := by
  have he := primitive_step hx hh le_rfl
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hh) (fee_pos _)).trans he)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
