import Mettapedia.Combinatorics.WitnessRigidity.TwinChord

/-!
# Paired witnesses fix a unique second input
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

def Regular (Q : X × X × Z → Y) (b : X) : Prop :=
  ∀ z, Function.Injective (fun y => Q (0,b+y,z) - Q (0,b-y,z))

def pos (Q : X × X × Z → Y) (x b : X) (z : Z) (t : X) := Q (x,b+t,z)

def neg (Q : X × X × Z → Y) (x b : X) (z : Z) (t : X) := Q (-x,b-t,z)

theorem identity (q : Quadratic Q) (x b : X) (z w : Z) (t : X) :
    pos Q x b z t - neg Q x b w t =
    (Q (x,b,z) - Q (-x,b,w)) + (Q (0,b+t,-z-w) - Q (0,b-t,-z-w)) := by
  have v := odd_add q (0,b,-z-w) (x,0,w-z) (0,t,0)
  have i : -z-w + (w-z) = z := by linear_combination (norm := abel) -triple z
  have j : -z-w - (w-z) = w := by linear_combination (norm := abel) -triple w
  simpa only [oddAt,pos,neg,Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,add_zero,zero_sub,
    sub_zero,i,j] using v

theorem make (q : Quadratic Q) (x b : X) (h : Regular Q b)
    (r : ∀ t, ∃ z, Q (x,t,z) = 0) (s : ∀ t, ∃ z, Q (-x,t,z) = 0) :
    Rows (pos Q x b) (neg Q x b) := by
  refine ⟨fun t => r _,fun t => s _,fun z w a c e => h (-z-w) ?_⟩
  simpa only [identity q,add_right_inj] using e

theorem avg (q : Quadratic Q) (x b : X) (z w : Z) (t : X) :
    pos Q x b z t + neg Q x b z t - (pos Q x b w t + neg Q x b w t) =
      -(Q (0,b,z)-Q (0,b,w)) := by
  simpa only [pos,neg,Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,zero_sub,add_zero,sub_zero]
    using across q (0,b,z) (x,t,0) (0,b,w)

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
