import MettapediaFourColor.LocalPortJunctionStops

/-!
# Colour any number of separate junctions after pruning

Each junction has at most one contact still capable of returning
or reaching another junction. Read its bit from that contact,
then reverse whole interior components where necessary.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

theorem choose_bits (openings : Pruned H S) (c : U → F2) :
    ∃ a : U → F2, ∀ ⦃i j⦄, Contact H S i j → ¬Stops H S i j → a i = c j := by
  have point (i : U) : ∃ v, ∀ j, Contact H S i j → ¬Stops H S i j → v = c j := by
    by_cases h : ∃ j, Contact H S i j ∧ ¬Stops H S i j
    · obtain ⟨j,e,b⟩ := h
      exact ⟨c j,fun _ f d => congrArg c (openings.2 e f b d)⟩
    exact ⟨0,fun j e b => (h ⟨j,e,b⟩).elim⟩
  choose a ha using point
  exact ⟨a,fun i j => ha i j⟩

theorem pruned (net : Network H S t) (h : Pruned H S) :
    ∃ a, Consistent H S t a := by
  obtain ⟨c,p⟩ := interior net
  obtain ⟨a,ha⟩ := choose_bits h c
  refine ⟨a,fun _ _ e i j => (h.1 e i j).elim,?_⟩
  intro i j k l e f d r
  have left : ¬Stops H S i j := fun b =>
    let eq := stops b f r
    d eq.1.symm eq.2.symm
  have right : ¬Stops H S k l := fun b =>
    let eq := stops b e r.symm
    d eq.1 eq.2
  rw [ha e left,ha f right]
  exact transmit net p e f d r

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
