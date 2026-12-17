import Mettapedia.Combinatorics.WitnessRigidity.TwinRigidity

/-!
# Translation of the central row
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

def move (Q : X × X × Z → Y) (x : X) (p : X × X × Z) := Q (p+(x,0,0))

omit [Module F X] [Module F Y] [Module F Z] [AddCommGroup Y] in
theorem move_value (x u t : X) (z : Z) : move Q x (u,t,z) = Q (x+u,t,z) := by
  simp [move,add_comm]

omit [Module F X] [Module F Y] [Module F Z] in
theorem move_polar (q : Quadratic Q) (x : X) (v w : X × X × Z) :
    polar (move Q x) v w = polar Q v w := by
  let c : X × X × Z := (x,0,0)
  have f := q.left c v w
  unfold polar at f ⊢
  change Q (v+w+c) - Q (v+c) - (Q (w+c) - Q (0+c)) = _
  rw [zero_add,add_comm (v+w),← add_assoc,add_comm v c,add_comm w c]
  linear_combination (norm := abel) f

omit [Module F X] [Module F Y] [Module F Z] in
theorem move_quad (q : Quadratic Q) (x : X) : Quadratic (move Q x) := by
  intro u v w
  rw [move_polar q,move_polar q,move_polar q,q]

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
