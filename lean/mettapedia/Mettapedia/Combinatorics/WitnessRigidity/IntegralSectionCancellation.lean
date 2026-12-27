import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionCost

/-!
# Cancellation in the two-coordinate coupling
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

omit [DecidableEq A] in
theorem right_cost (o j : A) (hn : 3 ≤ Fintype.card A) :
    variation (right o j) ≤ Fintype.card A := by
  rw [right]
  apply (variation_add _ _).trans
  rw [variation_scale,point_cost,mul_one,abs_of_nonneg (by omega)]
  have he := variation_sub (point j j) (point j o)
  rw [point_cost,point_cost] at he
  omega

theorem same_cost {o i : A} (h : o ≠ i) (hn : 3 ≤ Fintype.card A) :
    variation (left o i + right o i) ≤ 3 * (Fintype.card A : ℤ) - 5 := by
  let s := (univ.erase i).erase o
  have he : left o i + right o i =
      swaps o i s + ((Fintype.card A : ℤ) - 2) • point o i + point i i := by
    rw [left_ne h,right]
    unfold s
    abel
  rw [he]
  apply (variation_add _ _).trans
  apply (add_le_add_left (variation_add _ _) _).trans
  rw [variation_scale,point_cost,point_cost,mul_one,abs_of_nonneg (by omega)]
  have hh := swap_cost o i s
  rw [show s.card = Fintype.card A - 1 - 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ]] at hh
  omega

theorem different_form {o i j : A} (hi : o ≠ i) (hj : o ≠ j) (hne : j ≠ i) :
    left o i + right o j =
      (point i o + swaps o i (((univ.erase i).erase o).erase j)) +
      (point i j + ((Fintype.card A : ℤ) - 3) • point o j) +
      (point j j - point j o) := by
  have hm : j ∈ (univ.erase i).erase o :=
    mem_erase.mpr ⟨hj.symm,mem_erase.mpr ⟨hne,mem_univ _⟩⟩
  have hs : ((Fintype.card A : ℤ) - 2) • point o j =
      ((Fintype.card A : ℤ) - 3) • point o j + point o j := by
    rw [show (Fintype.card A : ℤ) - 2 = ((Fintype.card A : ℤ) - 3) + 1 by omega,
      add_smul,one_smul]
  rw [left_ne hi,right,hs,swaps,← add_sum_erase _ _ hm,swaps]
  abel

theorem different_cost {o i j : A} (hi : o ≠ i) (hj : o ≠ j) (hne : j ≠ i)
    (hn : 3 ≤ Fintype.card A) :
    variation (left o i + right o j) ≤ 3 * (Fintype.card A : ℤ) - 5 := by
  rw [different_form hi hj hne]
  apply (variation_add _ _).trans
  apply (add_le_add (variation_add _ _) (variation_sub _ _)).trans
  apply (add_le_add_left (add_le_add (variation_add _ _) (variation_add _ _)) _).trans
  rw [variation_scale,point_cost,point_cost,point_cost,point_cost,point_cost,mul_one,
    abs_of_nonneg (by omega)]
  have hh := swap_cost o i (((univ.erase i).erase o).erase j)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hj.symm,mem_erase.mpr ⟨hne,mem_univ _⟩⟩),
    card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),
    card_erase_of_mem (mem_univ i),card_univ] at hh
  omega

end Pair

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
