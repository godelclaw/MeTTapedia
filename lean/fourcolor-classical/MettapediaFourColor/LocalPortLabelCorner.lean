import MettapediaFourColor.LocalPortLabelCycle

/-!
# Recovering the two labels from the uncoloured triangles

Look across each edge of a blank triangle. Its opposite mark is
a label at both ends of that edge. Any number of triangles may
use a pin. At most two labels may accumulate there.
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

def blank (G : SimpleGraph V) (A : V → Prop) (i j k : V) :=
  (rest G A).Adj i j ∧ (rest G A).Adj i k ∧ (rest G A).Adj j k

def pins (G : SimpleGraph V) (A : V → Prop) (i : V) :=
  ∃ j k, blank G A i j k

def Across (G : SimpleGraph V) (A : V → Prop) (i j a : V) :=
  A a ∧ G.Adj i a ∧ G.Adj j a

def label (G : SimpleGraph V) (A : V → Prop) (i a : V) :=
  ∃ j k, blank G A i j k ∧ Across G A i j a

theorem blank.swap (h : blank G A i j k) : blank G A j i k :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem blank.turn (h : blank G A i j k) : blank G A i k j :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem pins.off (h : pins G A i) : ¬ A i := by
  obtain ⟨_,_,u⟩ := h
  exact u.1.2.1

theorem label.link (h : label G A i a) : A a ∧ G.Adj i a := by
  obtain ⟨_,_,_,x,y,_⟩ := h
  exact ⟨x,y⟩

theorem Across.flip (h : Across G A i j a) : Across G A j i a := ⟨h.1,h.2.2,h.2.1⟩

structure Corners (G : SimpleGraph V) (A : V → Prop) : Prop where
  free : ∀ ⦃i j⦄, G.Adj i j → A i → ¬ A j
  caps : ∀ ⦃i j k⦄, blank G A i j k → ∃ a b c,
    Across G A i j a ∧ Across G A i k b ∧ Across G A j k c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  most : ∀ ⦃i a b c⦄, label G A i a → label G A i b → label G A i c → a ≠ b →
    c = a ∨ c = b

theorem Corners.pair (s : Corners G A) (h : pins G A i) :
    ∃ a b, a ≠ b ∧ ∀ x, label G A i x ↔ x = a ∨ x = b := by
  obtain ⟨j,k,t⟩ := h
  obtain ⟨a,b,c,u,v,_,ne,_⟩ := s.caps t
  have x : label G A i a := ⟨j,k,t,u⟩
  have y : label G A i b := ⟨k,j,t.turn,v⟩
  refine ⟨a,b,ne,fun z => ⟨fun q => s.most x y q ne,?_⟩⟩
  rintro (rfl|rfl) <;> assumption

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
