import Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxesCycle

/-!
# Quadratic partitions for four and five items
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
open Finset CommonItem
open scoped Classical

variable {I : Type*} [Fintype I] [LinearOrder I]

def four : Fin 6 → Fin 4 → Option Bool :=
  ![![some true,none,none,some false],
    ![none,some false,some false,some true],
    ![some false,some false,some true,none],
    ![some false,some true,none,none],
    ![some true,some true,none,some true],
    ![some true,some false,some true,some true]]

theorem four_ok : DisjointCover any four := by
  unfold DisjointCover any fits accepts
  decide +kernel

theorem four_price (k : ℕ) : price four k = 2*k^2+3*k+1 := by
  simp [price,Fin.sum_univ_succ,Fin.prod_univ_succ,four,fee]
  ring

theorem four_upper : Count (hit (I := I) (U := Fin 4)) True
    (2*(Fintype.card I)^2+3*Fintype.card I+1) := by
  rw [← four_price]
  exact upper four_ok

def five : Fin 11 → Fin 5 → Option Bool :=
  ![![some true,none,none,some false,some false],
    ![none,none,some false,some false,some true],
    ![none,some false,some false,some true,none],
    ![some false,some false,some true,none,none],
    ![some false,some true,none,none,some false],
    ![some true,some true,none,some true,some false],
    ![some true,none,some true,some false,some true],
    ![none,some true,some false,some true,some true],
    ![some true,some false,some true,some true,none],
    ![some false,some true,some true,none,some true],
    ![some true,some true,some true,some true,some true]]

theorem five_ok : DisjointCover any five := by
  unfold DisjointCover any fits accepts
  decide +kernel

theorem five_price (k : ℕ) : price five k = 5*k^2+5*k+1 := by
  simp [price,Fin.sum_univ_succ,Fin.prod_univ_succ,five,fee]
  ring

theorem five_upper : Count (hit (I := I) (U := Fin 5)) True
    (5*(Fintype.card I)^2+5*Fintype.card I+1) := by
  rw [← five_price]
  exact upper five_ok

end Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
