import MettapediaFourColor.LocalPortIslandContact

/-!
# A structural supply test for both parts

First colour the designated induced graph. Edges between triangles
are allowed. The list argument then proves that this entire choice
extends, including all requests where the two parts meet.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : V → Prop} {x y z a b c : V} {t : V → Fin 3}

abbrev inside (G : SimpleGraph V) (H : V → Prop) := rest G (fun i => ¬ H i)

structure Test (G : SimpleGraph V) (H : V → Prop) : Prop
    extends Shape G H where
  contacts : Contacts G H
  degree : ∀ i, (inside G H).degree i ≤ 3
  free : (inside G H).CliqueFree 4

theorem supplied (s : Test G H) (sm : Small G H) : G.Colorable 3 := by
  classical
  obtain ⟨q⟩ := Mettapedia.GraphTheory.SubcubicThreeColouring.colourable
    (inside G H) (fun v => (degree_instance_independent (G := inside G H) v _ _).trans_le
      (s.degree v)) s.free
  have p := any_colours (t := q) s.toShape sm s.contacts
    (fun _ _ i j e => q.valid ⟨e,not_not.mpr i,not_not.mpr j⟩)
  exact ⟨p.choose⟩

omit [Fintype V] in
theorem one_group (p : Triple G H a b c x y z) (u : V → Prop)
    (left : ∀ ⦃i j⦄, H i → H j → u i → u j → i ≠ j → G.Adj i j)
    (right : ∀ ⦃i j⦄, H i → H j → ¬ u i → ¬ u j → i ≠ j → G.Adj i j) :
    G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
  by_cases i : u a
  · by_cases j : u b
    · exact .inl (left p.first p.second i j p.ab)
    by_cases k : u c
    · exact .inr (.inr (left p.first p.third i k p.ac))
    exact .inr (.inl (right p.second p.third j k p.bc))
  by_cases j : u b
  · by_cases k : u c
    · exact .inr (.inl (left p.second p.third j k p.bc))
    exact .inr (.inr (right p.first p.third i k p.ac))
  exact .inl (right p.first p.second i j p.ab)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands
