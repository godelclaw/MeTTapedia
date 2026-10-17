import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Cancellation of nonnegative counts by finite balance laws

Every row equates two sums of counts. A permutation certificate shows
that their combined left side contains the combined right side and a
distinguished count. Nonnegativity then forces that count to vanish.
The row meanings must be supplied by the application.
-/
namespace Mettapedia.GraphTheory.FourColor.Compositional.FiniteCountCancellation

set_option autoImplicit false

abbrev Row := List Nat × List Nat

def left (rows : List Row) : List Nat := rows.flatMap Prod.fst
def right (rows : List Row) : List Nat := rows.flatMap Prod.snd
def mass (counts : Nat → Nat) (indices : List Nat) : Nat := (indices.map counts).sum

theorem combined (counts : Nat → Nat) (rows : List Row)
    (balance : ∀ row ∈ rows, mass counts row.1 = mass counts row.2) :
    mass counts (left rows) = mass counts (right rows) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have head := balance row (by simp)
      have tail := ih (fun r hr => balance r (by simp [hr]))
      simpa only [left,right,List.flatMap_cons,mass,List.map_append,List.sum_append] using
        congrArg₂ (fun a b : Nat => a+b) head tail

theorem vanishes (counts : Nat → Nat) (rows : List Row) (distinguished : Nat)
    (slack : List Nat)
    (permutation : (left rows).Perm (distinguished :: (right rows ++ slack)))
    (balance : ∀ row ∈ rows, mass counts row.1 = mass counts row.2) :
    counts distinguished = 0 := by
  have same := combined counts rows balance
  have rearranged := (permutation.map counts).sum_eq
  change mass counts (left rows) = _ at rearranged
  simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append] at rearranged
  unfold mass at same rearranged
  omega

/-- Sorting checks only the finite integer accounting; it supplies no
interpretation of a row as a physical or mathematical balance law. -/
theorem permutation_of_sort_eq (a b : List Nat)
    (same : a.insertionSort (· ≤ ·) = b.insertionSort (· ≤ ·)) : a.Perm b := by
  exact (List.perm_insertionSort (· ≤ ·) a).symm.trans
    (same ▸ List.perm_insertionSort (· ≤ ·) b)

end Mettapedia.GraphTheory.FourColor.Compositional.FiniteCountCancellation
