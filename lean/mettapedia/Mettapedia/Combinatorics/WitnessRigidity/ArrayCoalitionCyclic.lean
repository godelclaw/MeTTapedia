import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionTypical

/-!
# Two cyclic families with identical labelled pair counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
abbrev Point := Fin 35
abbrev Test := Finset Point
abbrev Panel := Finset Test
variable {V : Panel} {i j x y : Point} {b : Bool} {T : Test}


def prototype : Bool → Panel
  | false => {{0,1,2,15},{0,3,7,12},{0,6,17,25}}
  | true  => {{0,1,3,8},{0,4,16,22},{0,1,10,21}}

def shift (i : Point) (T : Test) := T.image fun x => i+x

def cyclic (b : Bool) : Panel := univ.biUnion fun i => (prototype b).image (shift i)

def together (V : Panel) (i j : Point) := V.filter fun T => i ∈ T ∧ j ∈ T
def reach (V : Panel) (i j x : Point) := V.filter fun T => i ∈ T ∧ (j ∈ T ∨ x ∈ T)

def pattern (x : Point) : ℕ := if x = 0 then 12 else if x = 1 ∨ x = -1 then 2 else 1

def centered (b : Bool) : Panel :=
  (prototype b).biUnion fun T => T.image fun p => shift (-p) T

theorem prototype_size (b : Bool) : ∀ T ∈ prototype b, T.card = 4 := by
  intro T ht
  cases b <;> simp only [prototype,mem_insert,mem_singleton] at ht <;>
    rcases ht with rfl|rfl|rfl <;> decide +kernel

theorem centered_card (b : Bool) : (centered b).card = 12 := by
  cases b <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem centered_counts (b : Bool) :
    ∀ x, ((centered b).filter fun T => x ∈ T).card = pattern x := by
  cases b <;> decide +kernel

theorem centered_reach (b : Bool) :
    ((centered b).filter fun T => 1 ∈ T ∨ -1 ∈ T).card = if b then 4 else 3 := by
  cases b <;> decide +kernel

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
