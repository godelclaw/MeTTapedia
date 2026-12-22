import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic maps with injective odd part on finite subgroups

The ambient groups may be infinite. All counts take place inside a
finite subgroup expressed as a nonempty subtraction-closed set.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]

structure GroupSet (S : Finset X) : Prop where
  zero : 0 ∈ S
  sub : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x-y ∈ S

structure Regular (f : X → Y) (H : X → X → Y) : Prop where
  add : ∀ x y, f (x+y) = f x + f y - f 0 + H x y
  sub : ∀ x y z, H x (y-z) = H x y - H x z
  symm : ∀ x y, H x y = H y x
  odd : Function.Injective (fun x => f x - f (-x))

def ker (H : X → X → Y) (S : Finset X) (x : X) := S.filter fun y => H x y = 0

def mass (H : X → X → Y) (S : Finset X) := ∑ x ∈ S, #(ker H S x)

variable {S : Finset X} {f : X → Y} {H : X → X → Y} {x y : X}

omit [DecidableEq X] in
theorem GroupSet.neg (s : GroupSet S) (a : x ∈ S) : -x ∈ S := by
  simpa using s.sub s.zero a

omit [DecidableEq X] in
theorem GroupSet.add (s : GroupSet S) (a : x ∈ S) (b : y ∈ S) : x+y ∈ S := by
  simpa using s.sub a (s.neg b)

omit [DecidableEq X] in
theorem GroupSet.pos (s : GroupSet S) : 0 < #S := card_pos.mpr ⟨_,s.zero⟩

omit [DecidableEq X] [AddCommGroup Y] in
theorem GroupSet.values (s : GroupSet S) (f : X → Y) : 0 < #(S.image f) :=
  card_pos.mpr ⟨_,mem_image_of_mem f s.zero⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem Regular.zero (h : Regular f H) (x : X) : H x 0 = 0 := by
  simpa using h.sub x 0 0

omit [DecidableEq X] [DecidableEq Y] in
theorem Regular.neg (h : Regular f H) (x y : X) : H x (-y) = -H x y := by
  simpa [h.zero] using h.sub x 0 y

omit [DecidableEq X] in
theorem Regular.space (h : Regular f H) (s : GroupSet S) (x : X) :
    GroupSet (ker H S x) := by
  refine ⟨mem_filter.mpr ⟨s.zero,h.zero _⟩,?_⟩
  intro u v a b
  obtain ⟨i,p⟩ := mem_filter.mp a
  obtain ⟨j,q⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨s.sub i j,by rw [h.sub,p,q,sub_self]⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem Regular.cancel (h : Regular f H) {u v d : X}
    (a : f (d+u) = f u) (b : f (d+v) = f v) : H d (u-v) = 0 := by
  rw [h.sub]
  rw [h.add] at a b
  linear_combination (norm := abel) a - b

omit [DecidableEq X] in
theorem Regular.mass_pos (h : Regular f H) (s : GroupSet S) : 0 < mass H S :=
  sum_pos (fun i _ => (h.space s i).pos) ⟨_,s.zero⟩

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
