import Mettapedia.Combinatorics.WitnessRigidity.ComparisonIndicators

/-!
# Two-coordinate tests miss an obstruction even with the original inputs retained
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

def pair (Q : Map X Y I) (i j : I) : Map X Y Bool :=
  fun x y b => if b then Q x y i else Q x y j

def exampleMap : Map Bool Bool (Option Bool)
  | x,y,none => x && y
  | x,_,some true => x
  | _,y,some false => y

theorem retained : separate exampleMap := by
  constructor
  · intro x y w e
    exact congrFun e (some false)
  intro y x z e
  exact congrFun e (some true)

theorem all_pairs : ∀ i j, preserves (pair exampleMap i j) := by
  simp only [square_test,squares,touches,funext_iff,balanced]
  decide +kernel

theorem sharp : ¬passes exampleMap := by
  intro t
  have h := (t (none,false) (some true,true) (some false,true)).nested
    false true true false
  simp [probe,holds,exampleMap] at h

theorem necessary_three : ¬preserves exampleMap ∧
    ∀ i j, preserves (pair exampleMap i j) :=
  ⟨fun h => sharp h.passes,all_pairs⟩

def merged : Map Bool Bool Unit := fun x y _ => x && y

theorem collapse : preserves merged ∧ ¬localBits merged := by
  constructor
  · simp only [square_test,squares,touches,funext_iff,balanced]
    decide +kernel
  intro h
  have b := (h ()).balance false true false true
  simp [merged,bit] at b

def mixed : Map Bool Bool Bool :=
  fun x y b => if b then x && y else x || y

theorem cancellation :
    (∃ f : Score Bool, affine f ∧ ∀ x y, f (mixed x y) = bit x + bit y) ∧
    ∀ i, ¬oneParty (fun x y => mixed x y i) := by
  constructor
  · refine ⟨_,(affine_bit true).add (affine_bit false),?_⟩
    decide +kernel
  intro i e
  have b := e.balance false true false true
  cases i <;> simp [mixed,bit] at b

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
