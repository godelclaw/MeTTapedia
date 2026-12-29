import MettapediaFourColor.LocalPortExchangeTwin

/-!
# The same restored field from either puncture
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

def Clear (G : SimpleGraph W) (p : W → Ink) (a b : Ink) (X Y : W → Prop) :=
  ∀ ⦃i j⦄, G.Adj i j → X i → Y j → p i + p j ≠ a + b

theorem seals (ok : Proper G (change p X a)) : Sealed G p X a := by
  intro i j e u v h
  apply ok e
  rw [changed u,untouched v,← h,← add_assoc,(ink_zero _ _).mpr rfl,zero_add]

theorem symm_clear (h : Clear G p a b X Y) : Clear G p b a Y X := by
  intro i j e u v
  rw [add_comm b,add_comm (p i)]
  exact h e.symm v u

variable (d : Pair G p x y a b X Y)
include d
theorem Pair.exact : Proper G (paint p a b X Y) ↔ Clear G p a b X Y := by
  refine ⟨fun ok i j e u v eq => ok e ((d.conflict e).mpr ⟨.inl ⟨u,v⟩,eq⟩),?_⟩
  intro openSide i j e eq
  rcases (d.conflict e).mp eq with ⟨⟨u,v⟩|⟨u,v⟩,h⟩
  · exact openSide e u v h
  rw [add_comm] at h
  exact openSide e.symm v u h

/-- A single exceptional seam edge moves the defect. This by itself
does not say that the new defect is any easier to resolve. -/
theorem Pair.relocate (e : G.Adj i j) (u : X i) (v : Y j) (hit : p i + p j = a + b)
    (only : ∀ ⦃r s⦄, G.Adj r s → X r → Y s → p r + p s = a + b → r = i ∧ s = j) :
    Defect G i j (paint p a b X Y) := by
  refine ⟨(d.conflict e).mpr ⟨.inl ⟨u,v⟩,hit⟩,?_⟩
  intro r s h eq
  rcases (d.conflict h).mp eq with ⟨⟨k,l⟩|⟨k,l⟩,w⟩
  · exact .inl (only h k l w)
  rw [add_comm] at w
  exact .inr (only h.symm l k w).symm

theorem Pair.from_right [Finite W] (ok : Clear G p a b X Y) :
    Plan (erase G (· = y)) p (paint p a b X Y) (fun _ => True) := by
  have one : Proper (erase G (· = y)) p := d.turn.start.outside rfl fun _ _ => rfl
  have two : Proper (erase G (· = y)) (change (change p X a) Y b) :=
    fun _ _ e => (d.exact.mpr ok) e.2.2
  refine (d.left.plan one).keep ((seals two).plan (d.left.proper one)) ?_
  intro i
  by_cases u : X i
  · exact .inr (untouched (d.split _ u)).symm
  exact .inl (untouched u)

theorem Pair.both [Finite W] (ok : Clear G p a b X Y) :
    Proper G (paint p a b X Y) ∧
    Plan (erase G (· = x)) p (paint p a b X Y) (fun _ => True) ∧
    Plan (erase G (· = y)) p (paint p a b X Y) (fun _ => True) := by
  refine ⟨d.exact.mpr ok,?_,d.from_right ok⟩
  rw [d.comm]
  exact d.turn.from_right (symm_clear ok)

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
