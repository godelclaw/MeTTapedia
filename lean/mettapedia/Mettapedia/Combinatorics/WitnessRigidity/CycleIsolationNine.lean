import Mettapedia.Combinatorics.WitnessRigidity.CycleIsolationEnds

/-!
# Four endpoint choices agree and five disagree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
open Finset DynamicCover Profile ForestCut DistinctGraph CycleVolume MenuForce
open scoped Classical

variable {V : Type*} {u v w : V} {l p : List V} {x y z : V → Colour}
variable {a b : Colour}

def frame : Fin 9 → Colour × Colour × Colour :=
  ![(0,1,1),(0,2,2),(1,0,0),(1,2,2),(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1)]

theorem frame_ok (i : Fin 9) :
    triple (frame i).1 (frame i).2.1 (frame i).2.2 := by
  unfold triple
  decide +revert

theorem frame_inj : Function.Injective frame := by
  intro i j
  decide +revert

def total (n : ℕ) := 4 * (counts n).1 + 5 * (counts n).2

theorem frame_count (n : ℕ) :
    ∑ i : Fin 9, ways n (frame i).2.1 (frame i).2.2 = total n := by
  have eq : (univ.filter fun i => (frame i).2.1 = (frame i).2.2).card = 4 := by decide
  have ne : (univ.filter fun i => ¬(frame i).2.1 = (frame i).2.2).card = 5 := by decide
  unfold ways
  rw [sum_ite,sum_const,sum_const,eq,ne]
  rfl

theorem size_even (n : ℕ) (even : (n+3)%2 = 0) : total n = 3 * 2^(n+1) + 1 := by
  have := state n
  unfold total
  omega

theorem size_odd (n : ℕ) (odd : (n+3)%2 = 1) : total n + 1 = 3 * 2^(n+1) := by
  have := state n
  unfold total
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CycleIsolation
