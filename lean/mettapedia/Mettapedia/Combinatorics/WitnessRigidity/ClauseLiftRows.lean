import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftResidual

/-!
# All 256 possibilities for the projected selector set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

def bits (b c d e f g h i : Bool) (x : U) : Bool :=
  match x.val with
  | 0 => b
  | 1 => c
  | 2 => d
  | 3 => e
  | 4 => f
  | 5 => g
  | 6 => h
  | _ => i

theorem all_rows : ∀ b c d e f g h i : Bool, sparse (bits b c d e f g h i) ≤ 12 := by
  decide +kernel

theorem local_bound (A : Finset U) : (∑ y : Slice, max (∑ x ∈ A, residual x y) 0) ≤ 12 := by
  let a := fun x => decide (x ∈ A)
  have e : bits (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) = a := by
    funext x
    fin_cases x <;> rfl
  rw [reduce]
  change sparse a ≤ 12
  rw [← e]
  exact all_rows ..

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
