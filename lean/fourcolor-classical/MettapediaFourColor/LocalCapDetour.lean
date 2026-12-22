import MettapediaFourColor.LocalCapLeaves

/-!
# Going the long way around a complementary cycle

After deleting an edge of a finite two-regular graph only its ends
have degree one. They therefore lie in the same component. Any graph
keeping the remaining edges of that component keeps a detour.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {A T : SimpleGraph V} {x y : V}

theorem detour [DecidableRel A.Adj] (d : ∀ i, A.degree i = 2) (e : A.Adj x y)
    (keep : ∀ i j, A.Reachable x i → A.Adj i j → s(i, j) ≠ s(x, y) → T.Adj i j) :
    T.Reachable x y := by
  classical
  let B := A.deleteEdges {s(x,y)}
  have sub : B ≤ A := fun _ _ h => h.1
  have cap (u : V) : B.degree u ≤ 2 := (B.degree_le_of_le sub).trans_eq (d u)
  have leaf : B.degree x = 1 := by
    have h : B.neighborFinset x = (A.neighborFinset x).erase y := by
      ext i
      simp [B,e.ne,and_comm]
    rw [← card_neighborFinset_eq_degree,h,
      Finset.card_erase_of_mem ((A.mem_neighborFinset x y).mpr e),
      card_neighborFinset_eq_degree,d]
  obtain ⟨v,⟨n,l,t⟩,_⟩ := other_leaf cap leaf
  have eq : v = y := by
    by_contra z
    have h : B.neighborFinset v = A.neighborFinset v := by
      ext i
      simp [B,n,z]
    rw [← card_neighborFinset_eq_degree,h,card_neighborFinset_eq_degree,d] at l
    contradiction
  subst v
  clear l n e
  rw [reachable_iff_reflTransGen] at t
  suffices ∀ v, Relation.ReflTransGen B.Adj x v → T.Reachable x v from this y t
  intro v path
  induction path with
  | refl => exact .refl _
  | @tail a b u h ih =>
    have w := ((reachable_iff_reflTransGen _ _).mpr u).mono sub
    exact ih.trans (keep a b w h.1 (deleteEdges_adj.mp h).2).reachable

end
end FourColor.Augment.Local.Cap
