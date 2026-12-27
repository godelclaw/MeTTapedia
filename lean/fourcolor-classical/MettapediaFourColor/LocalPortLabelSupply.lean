import MettapediaFourColor.LocalPortLabelRim

/-!
# Colour-independent recognition and two reconstruction options

Both tests use the same local triangle labels. The first leaves
chains and rings to fill. The second permits branching away from
the pins under the neighbourhood and three-contact tests.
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

theorem BoundaryRead.chain (u : BoundaryRead G A l r) (s : Rim G A) :
    Chain G A (pins G A) l r := by
  refine ⟨s.free,fun _ m => m.off,fun _ _ => s.edge u.toLabels,?_,
    fun _ _ => u.sameSide s,?_,?_⟩
  · intro i h
    obtain ⟨j,e,m⟩ := s.anchors i h
    exact ⟨j,m,u.sameSide s h m e⟩
  · intro i j h k e
    simpa only [(u.ends i h).2,(u.ends j k).2] using s.meet h k e
  intro i j k a m n t e f x y z
  exact s.turn m n t e f (((u.ends i m).2 a).mpr x)
    (((u.ends j n).2 a).mpr y) (((u.ends k t).2 a).mpr z)

structure Fork (G : SimpleGraph V) (A : V → Prop) : Prop extends Front G A where
  low : ∀ ⦃i⦄, gap G A i → ∃ t : Finset V, t.card ≤ 3 ∧ ∀ j, (rest G A).Adj i j → j ∈ t
  shape : Shape (rest G A) (pins G A)
  window : ∀ ⦃i j k v w z⦄, Triple (rest G A) (pins G A) i j k v w z →
    Link G A i j ∨ Link G A j k ∨ Link G A i k

theorem Labels.frame (u : Labels G A l r) (s : Fork G A) : Frame G A (pins G A) l r where
  free := s.free
  away := fun _ h => h.off
  layout := ⟨fun _ _ i j e => s.edge u i j e.1,fun _ _ _ _ _ _ t =>
    (s.window t).imp (fun h => u.touch h)
      (fun e => e.imp (fun h => u.touch h) (fun h => u.touch h))⟩
  low := fun _ i j => s.low ⟨j,i⟩
  shape := s.shape

theorem reconstruction [Finite V] (s : Rim G A ∨ Fork G A) :
    ∃ l r, Labels G A l r ∧ Spans G (pins G A) l r ∧
      ∀ p, Reads (pins G A) l r p → Lifts G A (pins G A) l r p := by
  rcases s with s|s
  · obtain ⟨l,r,u⟩ := s.supply
    exact ⟨l,r,u.toLabels,u.span,fun _ ok => (u.chain s).lift ok⟩
  obtain ⟨l,r,u⟩ := s.labels
  exact ⟨l,r,u,u.span,fun _ ok => (u.frame s).lift ok⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
