import Mettapedia.Combinatorics.WitnessRigidity.TwinCenter
import Mettapedia.Combinatorics.WitnessRigidity.EnergyShear

/-!
# Two identities on parallel chords
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {Q : X → Y}

def oddAt (Q : X → Y) (c d : X) := Q (c+d) - Q (c-d)

theorem odd_add (q : Quadratic Q) (c d e : X) :
    oddAt Q c (d+e) = oddAt Q c d + oddAt Q c e := by
  have t := q.neg (-d) e
  have v := q.neg e d
  rw [symmetric (-d) e,v,symmetric e d,neg_neg] at t
  simp only [oddAt,Energy.difference q,LinearMap.neg_apply,Quadratic.lin_apply,q.left,neg_add]
  unfold polar at t
  linear_combination (norm := abel) -t

theorem across (q : Quadratic Q) (c d e : X) :
    Q (c+d) + Q (c-d) - (Q (e+d) + Q (e-d)) = -(Q c-Q e) := by
  have t := q.neg c d
  have v := q.neg e d
  simp only [polar] at t v
  rw [sub_eq_add_neg c d,sub_eq_add_neg e d]
  linear_combination (norm := abel) t - v + triple (Q c) - triple (Q e)

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
