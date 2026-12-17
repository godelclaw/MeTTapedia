import Mettapedia.Combinatorics.WitnessRigidity.TriadLarge
import Mettapedia.Combinatorics.WitnessRigidity.TriadIncidence

/-!
# Finding independent readings after deletions
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {I X V : Type*} [AddCommGroup V] [Module F V]

def Rich (v : X → V) (S : I → X → Prop) (n : ℕ) :=
  ∀ C : Finset I, #C ≤ n → ∀ x y, ∃ i ∉ C, ∃ z, S i z ∧ Outside (v x) (v y) (v z)

open PairShift
variable {Y Z : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {q : Point I Z → Y} {L : I → F → F → Z}
variable [Fintype I] [Module.Finite F Y] [Module.Finite F Z] {E : Z}

theorem robust (h : Quadratic q) (e : q 0 = 0)
    (sound : ∀ p, q p = 0 → Valid p.1 p.2.1)
    (r : Pairs q (vertical I Z E) (fun i => (block L i).mem)) {n : ℕ}
    (surplus : finrank F Z + 16 + n < Fintype.card I) :
    Rich (view (vertical I Z E) h e).axis (fun i => (block L i).mem) n := by
  intro C size x y
  by_contra! p
  let U := sub q (vertical I Z E) x y
  have t := sub_small (q := q) (vertical I Z E) x y
  have le : Fintype.card I ≤ finrank F Z + finrank F U * 4 + #C := by
    refine charge h e sound C U (fun i _ => r.ok i) ?_
    intro i a j b ne u s v l
    exact in_four _ h e (r.ok i _ s) (r.ok j _ l) (r.pair i j ne _ s _ l)
      (sub_contains _ h e (not_not.mp (mt outside.mpr (p i a u s))))
      (sub_contains _ h e (not_not.mp (mt outside.mpr (p j b v l))))
  unfold U at le
  omega

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
