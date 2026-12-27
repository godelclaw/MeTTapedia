import MettapediaFourColor.LocalPortFloodOpenNeighbour

/-!
# Following separated paths for only the two chosen openings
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

def Belts (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ v, 7 ≤ H.degree v → ExceptBall H v 5 v ∧ Belt H v

include geo in
theorem separate_steps (wide : Belts H) (low : SmallBall H 2 x) :
    SeparateSteps H (H.Adj x) := by
  rintro a b s t i j l r ⟨v,u,m⟩ ⟨w,z,n⟩ ne miss
  obtain ⟨zone,belt⟩ := wide v m
  have off (c : W) (mem : H.Adj x c) : c ≠ v :=
    fun e => Nat.not_lt_of_ge (low.step mem).here (e.symm ▸ m)
  have av := off a i
  have bv := off b j
  have va : ¬H.Adj v a := fun e => low.dark (.inr i) ⟨v,e.symm,m⟩
  have vb : ¬H.Adj v b := fun e => low.dark (.inr j) ⟨v,e.symm,m⟩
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

/-- Only neighbours of the chosen centre that also meet the
pentagon need to be clear. -/
def ClearAt (H : SimpleGraph W) [H.LocallyFinite] (p x : W) :=
  ¬SecondLight H x ∧ ∀ a, H.Adj x a → H.Adj p a → ¬SecondLight H a

include geo in
theorem ClearAt.window (wide : Belts H) (low : SmallBall H 2 p)
    (px : H.Adj p x) (clear : ClearAt H p x) : Window H p x := by
  have small : SmallBall H 2 x := by
    refine ⟨(low.step px).here, fun y e => ⟨((low.step px).step e).here,?_⟩⟩
    exact fun z f => Nat.le_of_not_gt fun h => clear.1 ⟨y,e,z,f,h⟩
  refine ⟨small,?_,separate_steps geo wide small⟩
  rintro a i (rfl|e)
  · rintro ⟨s,t,u⟩
    exact low.dark (.inr t) u
  exact clear.2 _ i e

end Flood

end
end FourColor.Augment.Local.Port.Height
