import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionCancellation
import Mathlib.Tactic.Ring

/-!
# The exact two-coordinate optimum at denominator one less than the alphabet size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

namespace Pair

variable [DecidableEq A]

theorem cell_cost (o i j : A) (hn : 3 ≤ Fintype.card A) :
    variation (left o i + right o j) ≤ 3 * (Fintype.card A : ℤ) - 5 := by
  by_cases hi : o = i
  · subst i
    rw [left_same]
    apply (variation_add _ _).trans
    rw [point_cost]
    have := right_cost o j hn
    omega
  by_cases hj : o = j
  · subst j
    apply (variation_add _ _).trans
    have hh : variation (right o o) = (Fintype.card A : ℤ) - 2 := by
      rw [right,sub_self,add_zero,variation_scale,point_cost,mul_one,abs_of_nonneg (by omega)]
    have := left_cost hi hn
    omega
  by_cases he : j = i
  · subst j
    exact same_cost hi hn
  · exact different_cost hi hj he hn

theorem upper_bound (o : A) (hn : 3 ≤ Fintype.card A) :
    Budget (coupling o) (3 * (Fintype.card A : ℤ) - 5) := by
  apply budget_iff.mpr
  intro a
  rw [coupling,lift_atom]
  exact cell_cost _ _ _ hn

omit [DecidableEq A] in
theorem optimum (o : A) (hn : 3 ≤ Fintype.card A) :
    Best Bool A ((Fintype.card A : ℤ) - 1) (3 * (Fintype.card A : ℤ) - 5) := by
  refine ⟨⟨coupling o,scaled o,upper_bound o hn⟩,?_⟩
  intro C hc
  let q := (Fintype.card A : ℤ)
  have he : (q - 1) * (q - 1) ^ 2 - (q - 2 - 1) * q ^ 2 = 3 * q - 1 := by ring
  have hh : (q - 2 - 1) * q ^ 2 < (q - 1) * (q - 1) ^ 2 := by
    apply sub_pos.mp
    rw [he]
    unfold q
    omega
  have ht := lower (fun _ : Bool => o) (k := q - 2) (D := q - 1) (L := C) (by
    rw [Fintype.card_bool,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ Fintype.card A),Nat.cast_one]
    exact hh) hc
  rw [Fintype.card_bool,show slope 2 = 2 by decide] at ht
  unfold q at ht
  omega

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
