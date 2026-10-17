import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Removing a leaf from a connected vertex shore

Only adjacency inside the original shore matters. The surviving shore
is connected whenever it is nonempty and every neighbour of the removed
vertex inside the shore is the same vertex.
-/
namespace Mettapedia.GraphTheory.FourColor.Compositional.ConnectedShoreLeafDeletion

open _root_.SimpleGraph
set_option autoImplicit false

theorem connected {V : Type*} {G : SimpleGraph V} (side : V → Prop) (tip : V)
    (conn : (G.induce {v | side v}).Connected)
    (leaf : ∀ a b, side a → side b → G.Adj tip a → G.Adj tip b → a=b)
    (nonempty : ∃ v, side v ∧ v ≠ tip) :
    (G.induce {v | side v ∧ v ≠ tip}).Connected := by
  let H := G.induce {v | side v}
  let remain : Set {v // side v} := {v | v.val ≠ tip}
  have pre : (H.induce remain).Preconnected := conn.preconnected.induce_of_degree_eq_one (by
    intro v gone a ha b hb
    have eq : v.val = tip := Classical.not_not.mp gone
    apply Subtype.ext
    exact leaf a.val b.val a.property b.property (eq ▸ ha) (eq ▸ hb))
  let flatten : H.induce remain →g G.induce {v | side v ∧ v ≠ tip} :=
    { toFun v := ⟨v.val.val,v.val.property,v.property⟩
      map_rel' := fun h => h }
  obtain ⟨v,hv,ne⟩ := nonempty
  letI : Nonempty {v | side v ∧ v ≠ tip} := ⟨⟨v,hv,ne⟩⟩
  refine ⟨pre.map flatten ?_⟩
  intro w
  exact ⟨⟨⟨w.val,w.property.1⟩,w.property.2⟩,rfl⟩

end Mettapedia.GraphTheory.FourColor.Compositional.ConnectedShoreLeafDeletion
