import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverBalance

/-!
# Two selectors on two additional positions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U : Type*} {A B : Select U}

abbrev rest (x : U ⊕ Bool → Bool) : U → Bool := x ∘ Sum.inl

/-- The two refinements are the inductive construction in Section 3 of
Biró, Howard, Keller, Trotter and Young, Interval partitions and Stanley depth. -/
def high (A B : Select U) : Select (U ⊕ Bool) := fun x =>
  if x (.inr true) then extend (B (rest x)) none (some true)
  else extend (A (rest x)) none (some false)

def low (A B : Select U) : Select (U ⊕ Bool) := fun x =>
  if x (.inr false) then
    if x (.inr true) then extend (B (rest x)) (some true) (some true)
    else extend (A (rest x)) (some true) (some false)
  else extend (B (rest x)) (some false) none

theorem upper (a : Selector A) (b : Selector B) : Selector (high A B) := by
  constructor
  · intro x
    cases t : x (.inr true) <;>
      simp [high,t,fits_extend,accepts,rest,a.inside,b.inside]
  intro x y h
  cases t : x (.inr true) <;> cases u : y (.inr true) <;>
    simp [high,t,u,fits_extend,accepts] at h ⊢
  · rw [show A (rest y) = A (rest x) from a.stable _ _ h]
  rw [show B (rest y) = B (rest x) from b.stable _ _ h]

theorem lower (a : Selector A) (b : Selector B) : Selector (low A B) := by
  constructor
  · intro x
    cases s : x (.inr false) <;> cases t : x (.inr true) <;>
      simp [low,s,t,fits_extend,accepts,rest,a.inside,b.inside]
  intro x y h
  cases s : x (.inr false)
  · cases v : y (.inr false) <;> simp [low,s,v,fits_extend,accepts] at h ⊢
    rw [show B (rest y) = B (rest x) from b.stable _ _ h]
  cases t : x (.inr true) <;> cases v : y (.inr false) <;> cases u : y (.inr true) <;>
    simp [low,s,t,v,u,fits_extend,accepts] at h ⊢
  · rw [show A (rest y) = A (rest x) from a.stable _ _ h]
  rw [show B (rest y) = B (rest x) from b.stable _ _ h]

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
