import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesExchange

/-!
# One column exchange moves a single incidence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Balance

variable {x y z : J} {Z : I → Finset J}

def move (Z : I → Finset J) (i : I) (x y : J) :=
  Function.update Z i (swapped x y (Z i))

theorem moved : move Z i x y i = swapped x y (Z i) := by simp [move]

theorem unmoved (h : j ≠ i) : move Z i x y j = Z j := by simp [move,h]

theorem Fresh.injective (h : Fresh Z x y i) (hz : Function.Injective Z) :
    Function.Injective (move Z i x y) := by
  intro j k he
  by_cases hj : j = i <;> by_cases hk : k = i
  · exact hj.trans hk.symm
  · rw [hj,moved,unmoved hk] at he
    exact (h.outside _ he).elim
  · rw [hk,moved,unmoved hj] at he
    exact (h.outside _ he.symm).elim
  rw [unmoved hj,unmoved hk] at he
  exact hz he

theorem uniform_move (hw : ∀ i, (Z i).card = k) (i : I) (x y : J) :
    ∀ j, (move Z i x y j).card = k := by
  intro j
  by_cases hh : j = i
  · rw [hh,moved,swapped,card_map,hw]
  rw [unmoved hh,hw]

variable [Fintype I]

theorem Fresh.less (h : Fresh Z x y i) :
    columnsToRows (move Z i x y) x = (columnsToRows Z x).erase i := by
  ext j
  by_cases hh : j = i
  · simp [binary_entry,hh,moved,swap_mem,h.second]
  simp [binary_entry,unmoved hh,hh]

theorem Fresh.more (h : Fresh Z x y i) :
    columnsToRows (move Z i x y) y = insert i (columnsToRows Z y) := by
  ext j
  by_cases hh : j = i
  · simp [binary_entry,hh,moved,swap_mem,h.first]
  simp [binary_entry,unmoved hh,hh]

theorem others (Z : I → Finset J) (i : I) (hx : z ≠ x) (hy : z ≠ y) :
    columnsToRows (move Z i x y) z = columnsToRows Z z := by
  ext j
  by_cases hh : j = i
  · simp [binary_entry,hh,moved,swap_mem,Equiv.swap_apply_def,hx,hy]
  simp [binary_entry,unmoved hh]

end Balance

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
