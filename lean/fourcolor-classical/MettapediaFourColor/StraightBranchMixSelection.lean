import MettapediaFourColor.StraightBranchMixEuler

/-!
# Where seven-valent and larger neighbours must coexist
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Mix
open Port.Height.Flood

/-- This predicate has no reference to a colour, charging function or repair. -/
def JunctionAt (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  G.degree p = 5 ∧ (∃ x, G.Adj p x ∧ G.degree x = 5) ∧ Seven G p ∧ Tall G p

def junctions (G : SimpleGraph W) [G.LocallyFinite] :=
  Finset.univ.filter (JunctionAt G)

theorem pointed (m : p ∈ marks G) : JunctionAt G p := by
  obtain ⟨hp, b, s, a⟩ := Finset.mem_filter.mp m
  refine ⟨(Finset.mem_filter.mp hp).2, ?_, s, b⟩
  rcases a with ⟨x, _, e, _, _, dx, _⟩ | a
  · exact ⟨x,e,dx⟩
  by_contra off
  have stop (h) : ¬Bump G p h := by
    rintro ⟨x, e, _, d⟩
    exact off ⟨x,e,d⟩
  simp [dues, tollTo, tollAt, facing, stop] at a

theorem upper : contacts G ≤ Wide.contacts G + (junctions G).card :=
  Nat.add_le_add_left (Finset.card_le_card fun _ e =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, pointed e⟩) _

/-- Either a window, disk or branch move is available, or there
are many short mixed contacts. All the tests refer to the embedding. -/
def Opportunity (geo : WheelGeometricDomain.Data R) : Prop :=
  ¬ Still R ∨ SmallMove geo ∨ Repair R ∨ Repair (reflect R) ∨ Supplies R

include geo
theorem selection :
    Opportunity geo ∨ 120 + 5 * Relief.longRims G ≤ 6 * Wide.contacts G + loss G := by
  by_cases a : Opportunity geo
  · exact .inl a
  right
  unfold Opportunity at a
  push Not at a
  obtain ⟨st, off, front, back, disks⟩ := a
  exact forced geo ⟨shape geo st.guards off, st, front, back⟩ disks off

theorem supply (short : Wide.contacts G + (junctions G).card < 20) :
    Opportunity geo := by
  rcases selection geo with a|bound
  · exact a
  by_contra no
  have still : Still R := of_not_not fun h => no (.inl h)
  have := cap geo still.guards
  have up := upper (G := G)
  unfold contacts at up
  omega

end Mix

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
