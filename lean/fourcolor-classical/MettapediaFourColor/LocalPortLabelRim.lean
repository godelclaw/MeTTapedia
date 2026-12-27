import MettapediaFourColor.LocalPortLabelFront

/-!
# Propagation across seams with no blank triangle

A vertex not in a triangle borrows the pair on an adjacent pin.
All such neighbours must identify the same pair. Consecutive
vertices meet at one label and turn at the other. The test only
uses local incidences, even around a closed ring.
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

abbrev gap (G : SimpleGraph V) (A : V → Prop) := loose A (pins G A)

def borrow (G : SimpleGraph V) (A : V → Prop) (i a : V) :=
  ∃ j, G.Adj i j ∧ label G A j a

structure Rim (G : SimpleGraph V) (A : V → Prop) : Prop extends Front G A where
  anchors : ∀ i, gap G A i → ∃ j, G.Adj i j ∧ pins G A j
  same : ∀ ⦃i j a⦄, gap G A i → G.Adj i j → pins G A j → borrow G A i a → label G A j a
  meet : ∀ ⦃i j⦄, gap G A i → gap G A j → G.Adj i j →
    ∃! a, borrow G A i a ∧ borrow G A j a
  turn : ∀ ⦃i j k a⦄, gap G A i → gap G A j → gap G A k → G.Adj i j → G.Adj j k →
    borrow G A i a → borrow G A j a → borrow G A k a → i = k

structure BoundaryRead (G : SimpleGraph V) (A : V → Prop) (l r : V → V) : Prop
    extends Labels G A l r where
  ends : ∀ i, gap G A i → l i ≠ r i ∧ ∀ x, borrow G A i x ↔ EndAt l r i x

theorem Rim.supply (s : Rim G A) : ∃ l r, BoundaryRead G A l r := by
  obtain ⟨l,r,u⟩ := s.labels
  have pick (i) : ∃ j, (gap G A i → G.Adj i j ∧ pins G A j) ∧ (pins G A i → j = i) := by
    by_cases h : gap G A i
    · obtain ⟨j,e,m⟩ := s.anchors i h
      exact ⟨j,fun _ => ⟨e,m⟩,fun k => (h.2 k).elim⟩
    exact ⟨i,fun m => (h m).elim,fun _ => rfl⟩
  choose v hv using pick
  refine ⟨l ∘ v,r ∘ v,⟨⟨?_⟩,?_⟩⟩
  · intro i h
    simpa only [Function.comp_apply,(hv i).2 h] using u.sides i h
  intro i h
  obtain ⟨e,m⟩ := (hv i).1 h
  obtain ⟨ne,w⟩ := u.sides _ m
  refine ⟨ne,fun x => ?_⟩
  have eq : borrow G A i x ↔ label G A (v i) x :=
    ⟨s.same h e m,fun t => ⟨_,e,t⟩⟩
  rw [eq,w,EndAt]
  simp only [Function.comp_apply,eq_comm (a := x)]

theorem BoundaryRead.sameSide (u : BoundaryRead G A l r) (s : Rim G A)
    (h : gap G A i) (m : pins G A j) (e : G.Adj i j) :
    Side l r j (l i) (r i) := by
  obtain ⟨ne,w⟩ := u.ends i h
  exact u.side (s.same h e m ((w _).mpr (.inl rfl)))
    (s.same h e m ((w _).mpr (.inr rfl))) ne

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
