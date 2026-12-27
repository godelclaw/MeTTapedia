import MettapediaFourColor.LocalPortLabelCoarse
import MettapediaFourColor.AntiprismColouring

/-!
# An unconditional source of the coarse colouring

A capped antiprism of any rim size at least five is coloured by
the independent fan theorem. Some edges of the antiprism can be
absent on the coarse graph. In particular there need not be an
edge to a pole inside a ring of unpinned vertices.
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
variable {V : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → V} {p : V → Ink} {i j k a b c : V}

def Capped (G : SimpleGraph V) :=
  ∃ n, ∃ f : G →g FiniteAntiprism.graph n, Function.Injective f

theorem Capped.colour (c : Capped G) : paintable G := by
  obtain ⟨n,f,_⟩ := c
  obtain ⟨q⟩ := FiniteAntiprism.all_four_colourable n
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Ink = 4)
  exact ⟨fun i => e.symm (q (f i)),fun _ _ h => e.symm.injective.ne (q.valid (f.map_adj h))⟩

theorem Capped.refine [Finite V] (s : Rim G A ∨ Fork G A) (c : Capped (coarse G A)) :
    ∃ b, Vertex.Proper G b ∧ ∀ i, b i = 0 ↔ A i := by
  obtain ⟨_,u⟩ := c.colour
  obtain ⟨b,w,m,_⟩ := restore s u
  exact ⟨b,w,m⟩

/-- The hierarchy uses only adjacency tests. A proper reduction
retains a strict subset and must account for at least one triangle. -/
inductive Layers : {V : Type} → SimpleGraph V → Prop
  | cap {V : Type} {G : SimpleGraph V} (base : Capped G) : Layers G
  | peel {V : Type} {G : SimpleGraph V} {A : V → Prop} {i : V}
      (hit : pins G A i) (s : Rim G A ∨ Fork G A) (next : Layers (coarse G A)) : Layers G

theorem Layers.colour [fin : Finite V] (layers : Layers G) : paintable G := by
  revert fin
  induction layers with
  | cap b => intro; exact b.colour
  | peel _ s _ ih => intro; exact descend s ih

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
