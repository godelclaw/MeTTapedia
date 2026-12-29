import MettapediaFourColor.LocalPortExchangeJoin
import MettapediaFourColor.LocalPortShiftExact

/-!
# Combining exchanges calculated at opposite openings
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Twin

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W} {a b : Ink}
  {X Y : W → Prop}

/-- Two sets each closed for its own difference after removing
the opposite endpoint. No other separation is required. -/
structure Pair (G : SimpleGraph W) (p : W → Ink) (x y : W)
    (a b : Ink) (X Y : W → Prop) : Prop where
  start : Defect G x y p
  basis : Shift.Basis a b
  first : X x
  last : Y y
  split : ∀ i, X i → ¬Y i
  left : Sealed (erase G (· = y)) p X a
  right : Sealed (erase G (· = x)) p Y b

def paint (p : W → Ink) (a b : Ink) (X Y : W → Prop) := change (change p X a) Y b

theorem turn_defect (d : Defect G x y p) : Defect G y x p := by
  refine ⟨d.1.symm,fun i j e h => ?_⟩
  exact Or.symm (d.2 e h)

variable (d : Pair G p x y a b X Y)
include d

theorem Pair.turn : Pair G p y x b a Y X :=
  ⟨turn_defect d.start,⟨d.basis.right,d.basis.left,d.basis.diff.symm⟩,d.last,d.first,
    fun i u v => d.split i v u,d.right,d.left⟩

theorem Pair.comm : paint p a b X Y = paint p b a Y X := by
  ext1 i
  by_cases u : X i
  · rw [paint,untouched (d.split _ u),changed u,paint,changed u,untouched (d.split _ u)]
  rw [paint,paint,untouched u]
  by_cases v : Y i
  · rw [changed v,untouched u,changed v]
  rw [untouched v,untouched u,untouched v]

theorem Pair.inside (v : X i) : paint p a b X Y i = p i + a := by
  rw [paint,untouched (d.split _ v),changed v]

/-- Every new conflict is a cross edge of the third difference,
and every such edge is a conflict. This holds even when there are
arbitrarily many contacts between the two exchanges. -/
theorem Pair.conflict (e : G.Adj i j) :
    paint p a b X Y i = paint p a b X Y j ↔
      (X i ∧ Y j ∨ Y i ∧ X j) ∧ p i + p j = a + b := by
  have within {i j : W} (e : G.Adj i j) (u : ¬Y i) (v : ¬Y j) :
      paint p a b X Y i ≠ paint p a b X Y j := by
    have ok : Proper (erase G (· = y)) p :=
      d.turn.start.outside rfl fun _ _ => rfl
    rw [paint,untouched u,untouched v]
    exact d.left.proper ok ⟨fun h => u (h.symm ▸ d.last),fun h => v (h.symm ▸ d.last),e⟩
  have without {i j : W} (e : G.Adj i j) (u : ¬X i) (v : ¬X j) :
      paint p a b X Y i ≠ paint p a b X Y j := by
    have ok : Proper (erase G (· = x)) p := d.start.outside rfl fun _ _ => rfl
    rw [d.comm,paint,untouched u,untouched v]
    exact d.right.proper ok ⟨fun h => u (h.symm ▸ d.first),fun h => v (h.symm ▸ d.first),e⟩
  have cross {i j : W} (u : X i) (v : Y j) :
      paint p a b X Y i = paint p a b X Y j ↔ p i + p j = a + b := by
    rw [d.inside u,paint,changed v,untouched (d.turn.split _ v),Shift.collide]
  have support : paint p a b X Y i = paint p a b X Y j → (X i ∧ Y j ∨ Y i ∧ X j) := by
    intro eq
    by_cases u : X i
    · exact .inl ⟨u,Classical.byContradiction fun v => within e (d.split _ u) v eq⟩
    have v : X j := Classical.byContradiction fun h => without e u h eq
    exact .inr ⟨Classical.byContradiction fun h => within e h (d.split _ v) eq,v⟩
  have eq (h : X i ∧ Y j ∨ Y i ∧ X j) :
      paint p a b X Y i = paint p a b X Y j ↔ p i + p j = a + b := by
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · exact cross u v
    rw [eq_comm,cross v u,add_comm (p j)]
  exact ⟨fun h => ⟨support h,(eq (support h)).mp h⟩,fun h => (eq h.1).mpr h.2⟩

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
