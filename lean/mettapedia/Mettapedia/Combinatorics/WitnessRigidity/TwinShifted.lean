import Mettapedia.Combinatorics.WitnessRigidity.TwinMove

/-!
# At equality every second vector on the middle row has at most one witness
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

theorem regular_all (q : Quadratic Q)
    (inj : ∀ z, Function.Injective (fun y => Q (0,y,z))) (b : X) : Regular Q b := by
  intro z x y g
  have v (t : X) : oddAt Q (0,b,z) (0,t,0) = Q (0,b+t,z) - Q (0,b-t,z) := by
    simp [oddAt]
  dsimp only at g
  have e := odd_add q (0,b,z) (0,y,0) (0,x-y,0)
  rw [show (0,y,0)+(0,x-y,0) = ((0,x,0) : X × X × Z) by simp,v,v,v,g] at e
  have r : b+(x-y) = b-(x-y) := inj z (sub_eq_zero.mp (by
    exact (left_eq_add.mp e)))
  have d : x-y + (x-y) = 0 := by linear_combination (norm := abel) r
  exact sub_eq_zero.mp (neg_eq_zero.mp (by rwa [twice] at d))

variable [Fintype X] [Fintype Z]

theorem injective_at (q : Quadratic Q)
    (inj : ∀ z, Function.Injective (fun y => Q (0,y,z)))
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (u : X) (p : ∀ t, ∃ z, Q (u,t,z) = 0) (m : ∀ t, ∃ z, Q (-u,t,z) = 0) (b : X) :
    Function.Injective (fun z => Q (0,b,z)) := by
  have r := make q u b (regular_all q inj b) p m
  obtain ⟨g⟩ := r.fill n
  apply r.inj g
  intro z w e t
  apply sub_eq_zero.mp
  rw [avg q]
  simp [e]

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
