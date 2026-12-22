import MettapediaFourColor.LocalEscortTarget

/-!
# Thirty edits suffice for strict completion from every bare maximum cut

The Tait colouring is a hypothesis in the forward construction.
On the reverse implication the terminal state supplies the colouring.
The edited edges need not be close together.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}
variable [Fintype V] [DecidableRel G.Adj]

theorem sparse (g : Geometry G) (a : State G M p)
    (few : 10 * size M ≤ 3 * Fintype.card V) :
    (∃ b : Actual G, StrictPath (Width 30) (now a) b ∧ ∀ x, ¬Free b.val.1 x) ↔
      TaitColorable G := by
  constructor
  · rintro ⟨b,_,h⟩
    exact Augment.terminal g.triples b.property h
  intro t
  obtain ⟨N,q,n,e,d⟩ := target g t a.sub few
  obtain ⟨b,w,r⟩ := follow g a e n d
  refine ⟨b,w,?_⟩
  rw [r]
  exact fun i f => (n.hit i).elim fun _ h => f _ h

theorem peak_iff (g : Geometry G) (c : Peak G p) :
    (∃ b : Actual G, StrictPath (Width 30) (now (base (c.stable g))) b ∧
      ∀ x, ¬Free b.val.1 x) ↔ TaitColorable G :=
  sparse g _ (Density.four_fifths g c)

end
end FourColor.Augment.Local.Escort
