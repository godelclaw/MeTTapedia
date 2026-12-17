import Mettapedia.Combinatorics.WitnessRigidity.TwinShifted

/-!
# A common image forced by the second difference alone
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × X × Z → Y}

def mark (Q : X × X × Z → Y) (u d : X) := Q 0 + Q (u,d,0) + Q (-u,-d,0)

theorem read_mark (q : Quadratic Q) {u b d : X} {z : Z}
    (i : pos Q u b z d = 0) (j : neg Q u b z d = 0) :
    Q (0,b,z) = mark Q u d := by
  have v := across q (0,b,z) (u,d,0) 0
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,zero_add,zero_sub,add_zero,sub_zero,
    Prod.neg_mk,neg_zero] at v
  unfold pos at i
  unfold neg at j
  rw [i,j] at v
  unfold mark
  linear_combination (norm := abel) v

variable [Fintype X] [Fintype Z]

theorem exchange (q : Quadratic Q)
    (inj : ∀ z, Function.Injective (fun y => Q (0,y,z)))
    (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X)
    (u : X) (p : ∀ t, ∃ z, Q (u,t,z) = 0) (m : ∀ t, ∃ z, Q (-u,t,z) = 0) (z : Z) :
    ∃ f : X ≃ X, ∀ b, Q (0,b,z) = mark Q u (f b) := by
  have e (b : X) : ∃ d, Q (0,b,z) = mark Q u d := by
    obtain ⟨g⟩ := (make q u b (regular_all q inj b) p m).fill n
    exact ⟨g.cell (z,z),read_mark q (g.row z z) (g.col z z)⟩
  choose f h using e
  have j : Function.Injective f := by
    intro a b v
    exact inj z ((h a).trans (by rw [v]; exact (h b).symm))
  exact ⟨Equiv.ofBijective f ⟨j,Finite.surjective_of_injective j⟩,h⟩

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
