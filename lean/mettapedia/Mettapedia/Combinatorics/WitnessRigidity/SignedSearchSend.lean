import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchPaths

/-!
# Sending one bit followed by a continuation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

def alice (p : X → Bool) (t : Bool → Tree X Y L) :=
  Tree.left (fun x => p x) (t true) (t false)

def bob (p : Y → Bool) (t : Bool → Tree X Y L) :=
  Tree.right (fun y => p y) (t true) (t false)

theorem aout (p : X → Bool) (t : Bool → Tree X Y L) (x : X) (y : Y) :
    (alice p t).output x y = (t (p x)).output x y := by
  cases h : p x <;> simp [alice,Tree.output,h]

theorem bout (p : Y → Bool) (t : Bool → Tree X Y L) (x : X) (y : Y) :
    (bob p t).output x y = (t (p y)).output x y := by
  cases h : p y <;> simp [bob,Tree.output,h]

theorem adepth {n : ℕ} (p : X → Bool) (t : Bool → Tree X Y L)
    (e : ∀ b, (t b).depth = n) : (alice p t).depth = n + 1 := by
  simp [alice,Tree.depth,e]

theorem bdepth {n : ℕ} (p : Y → Bool) (t : Bool → Tree X Y L)
    (e : ∀ b, (t b).depth = n) : (bob p t).depth = n + 1 := by
  simp [bob,Tree.depth,e]

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
