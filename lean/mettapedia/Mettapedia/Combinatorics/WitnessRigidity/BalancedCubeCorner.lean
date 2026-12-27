import Mettapedia.Combinatorics.WitnessRigidity.RootPackingGap
import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeRobust

/-!
# Roots and descending paths in a punctured cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

variable {i j : I} {x y : Vertex I} {U : Finset (Vertex I)}

def unit (i : I) : Vertex I :=
  ⟨FairCube.flip i blank,fun h => by have he := congrFun h i; simp [flip_at,blank] at he⟩

def edge (x y : Vertex I) := ∃ i, FairCube.flip i x.val = y.val

@[simp] theorem unit_at (i : I) : (unit i).val i = true := by simp [unit,flip_at,blank]

theorem unit_else (h : j ≠ i) : (unit i).val j = false := by
  simp [unit,flip_else h,blank]

theorem unit_inj : Function.Injective (unit (I := I)) := by
  intro i j h
  by_contra hn
  have he := unit_at i
  rw [h,unit_else hn] at he
  contradiction

theorem second (h : x ≠ unit i) (hi : x.val i = true) :
    ∃ j, j ≠ i ∧ x.val j = true := by
  by_contra! hn
  apply h
  ext j
  by_cases hj : j = i
  · simp [hj,hi]
  · simp [unit_else hj,hn j hj]

variable [Fintype I]

theorem clear (h : x ≠ unit i) (hi : x.val i = true) :
    ∃ y : Vertex I, y.val = FairCube.flip i x.val ∧ edge y x ∧
      (active y.val).card < (active x.val).card := by
  have hh : FairCube.flip i x.val ≠ blank := by
    intro he
    apply h
    exact Subtype.ext ((twice i x.val).symm.trans (congrArg (FairCube.flip i) he))
  have he : active (FairCube.flip i x.val) = (active x.val).erase i := by
    ext j
    by_cases hj : j = i
    · simp [active,hj,flip_at,hi]
    · simp [active,flip_else hj,hj]
  refine ⟨⟨_,hh⟩,rfl,⟨i,twice i x.val⟩,?_⟩
  rw [he]
  exact card_erase_lt_of_mem (by simp [active,hi])

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
