import MettapediaFourColor.LocalPortFloodShortReturn

/-!
# Two independent contacts require two separated neighbours
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}

def Lit (H : SimpleGraph W) [H.LocallyFinite] (s : W) :=
  ∃ v, H.Adj s v ∧ 7 ≤ H.degree v

/-- Two nonadjacent first steps cannot meet or become adjacent on
their next steps in the two layers around the pentagon. -/
def Detached (H : SimpleGraph W) [H.LocallyFinite] (p : W) :=
  ∀ ⦃a b s t⦄, CloseTwo H a p → CloseTwo H b p → H.Adj a s → H.Adj b t →
    Lit H s → Lit H t → s ≠ t → ¬H.Adj s t → a ≠ b ∧ ¬H.Adj a b

theorem SmallBall.unlit (h : SmallBall H 3 p) (e : CloseTwo H a p) : ¬Lit H a := by
  rintro ⟨v,f,k⟩
  apply Nat.not_lt_of_ge _ k
  rcases e with (rfl|l)|⟨x,l,r⟩
  · exact (h.step f).here
  · exact ((h.step l).step f).here
  exact (((h.step l).step r).step f).here

include geo in
theorem detached (h : SmallBall H 3 p)
    (wide : ∀ a s v, CloseTwo H a p → H.Adj a s → H.Adj s v → 7 ≤ H.degree v →
      ExceptBall H v 5 v ∧ Belt H v) : Detached H p := by
  rintro a b s t x y l r ⟨v,u,m⟩ ⟨w,z,n⟩ ne miss
  obtain ⟨zone,belt⟩ := wide a s v x l u m
  have off (c : W) (mem : CloseTwo H c p) : c ≠ v := by
    rintro rfl
    rcases mem with (rfl|e)|⟨_,e,f⟩
    · exact Nat.not_lt_of_ge h.here m
    · exact Nat.not_lt_of_ge (h.step e).here m
    exact Nat.not_lt_of_ge ((h.step e).step f).here m
  have av := off a x
  have bv := off b y
  have va : ¬H.Adj v a := fun e => h.unlit x ⟨v,e.symm,m⟩
  have vb : ¬H.Adj v b := fun e => h.unlit y ⟨v,e.symm,m⟩
  have ball := (zone.step u.symm).step l.symm
  constructor
  · rintro rfl
    have same := ((ball.step r).step z).here n
    subst w
    exact miss ((square geo u.symm l.symm r z av.symm ne).resolve_left va)
  intro e
  have same := (((ball.step e).step r).step z).here n
  subst w
  exact no_short_return geo belt.first u.symm l.symm e r z va vb av bv ne miss

end Flood

end
end FourColor.Augment.Local.Port.Height
