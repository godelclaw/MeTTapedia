import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatDirections

/-!
# Product bound from two different kernel restrictions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {M : Family I J Y}

theorem bound (P : Vec I → Y) (h : Midpoint M) (g : Kernel M) :
    2 ^ (Fintype.card I + Fintype.card J) ≤ #(univ.image (observe P M)) := by
  have v := (energy P h g).trans (Nat.mul_le_mul_right _ (sum_directions h g))
  have p := (Orbit.collision univ (observe P M)).trans (Nat.mul_le_mul_left _ v)
  have size : #(univ : Finset (Source I J)) = 6 ^ Fintype.card I * 2 ^ Fintype.card J := by
    rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fun,ZMod.card,Fintype.card_bool,← mul_pow,show (2 : ℕ)*3 = 6 by decide]
  have z : (#(univ : Finset (Source I J)))^2 =
      2 ^ (Fintype.card I + Fintype.card J) * (18 ^ Fintype.card I * 2 ^ Fintype.card J) := by
    rw [size,mul_pow,← pow_mul (6:ℕ),mul_comm (Fintype.card I) 2,pow_mul,
      show (6:ℕ)^2 = 2*18 by decide,mul_pow,pow_add]
    ring
  rw [z] at p
  exact Nat.le_of_mul_le_mul_right p (by positivity)

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
