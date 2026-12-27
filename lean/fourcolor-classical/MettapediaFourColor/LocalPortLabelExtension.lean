import MettapediaFourColor.LocalPortLabelSide

/-!
# Shared edge readings through an unpinned region

The same triangle test for sides applies to neighbours and to the
three-pin obstruction from a component of unpinned vertices. In the
latter test only two of the three contacts need to be separated.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → U} {p : U → Ink} {i j k : V} {a b c : U}

structure Layout (G : SimpleGraph V) (H : V → Prop) (l r : V → U) : Prop where
  neighbours : ∀ ⦃i j⦄, H i → H j → G.Adj i j → Touch H l r i j
  window : ∀ ⦃i j k v w z⦄, Triple G H i j k v w z →
    Touch H l r i j ∨ Touch H l r j k ∨ Touch H l r i k

theorem of_contacts (con : Contacts G H)
    (test : ∀ ⦃i j⦄, H i → H j → G.Adj i j → Touch H l r i j) :
    Layout G H l r := by
  refine ⟨test,?_⟩
  intro i j k v w z u
  rcases con u with e|e|e
  · exact .inl (test u.first u.second e)
  · exact .inr (.inl (test u.second u.third e))
  exact .inr (.inr (test u.first u.third e))

theorem fill [Fintype V] (shape : Shape G H) (sm : Small G H)
    (layout : Layout G H l r) (ok : Reads H l r p) :
    ∃ c : G.Coloring (Fin 3), ∀ i, H i → LowFaces.palette (c i) = reading l r p i := by
  let t := fun i => name (reading l r p i)
  have both : ∀ ⦃i j⦄, H i → H j → G.Adj i j → t i ≠ t j :=
    fun _ _ i j e => (layout.neighbours i j e).different ok i j
  obtain ⟨q,fixed,eq⟩ := select_names shape both
  have yes : EndPiece.Extends G H q := by
    apply extended shape sm fixed
    intro i j k v w z u
    rw [eq i u.first,eq j u.second,eq k u.third]
    intro a b
    rcases layout.window u with h|h|h
    · exact h.different ok u.first u.second a
    · exact h.different ok u.second u.third b
    exact h.different ok u.first u.third (a.trans b)
  obtain ⟨c,m⟩ := yes
  exact ⟨c,fun i h => by rw [m i h,eq i h]; exact decoded _ (nonzero ok h)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
