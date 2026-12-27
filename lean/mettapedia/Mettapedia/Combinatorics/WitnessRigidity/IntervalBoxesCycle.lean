import Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesCost

/-!
# Exact accepting partition number on three items
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
open Finset CommonItem
open scoped Classical

variable {I : Type*} [Fintype I] [LinearOrder I] [Nontrivial I]

def cycle : Fin 4 → Fin 3 → Option Bool :=
  ![![some true,some false,none],
    ![none,some true,some false],
    ![some false,none,some true],
    ![some true,some true,some true]]

theorem cycle_ok : DisjointCover any cycle := by
  unfold DisjointCover any fits accepts
  decide +kernel

theorem cycle_price (k : ℕ) : price cycle k = 3*k+1 := by
  simp [price,Fin.sum_univ_succ,Fin.prod_univ_succ,cycle,fee]
  ring

theorem three_exact :
    IsLeast {n | Count (hit (I := I) (U := Fin 3)) True n} (3 * Fintype.card I + 1) := by
  constructor
  · rw [← cycle_price]
    exact upper cycle_ok
  rintro n ⟨_,_,p⟩
  have e := disjoint_lower (m := 2) (Fintype.card_fin 3) (p trivial)
  simpa [Nat.mul_comm] using e

end Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
