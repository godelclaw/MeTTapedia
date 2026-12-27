import MettapediaFourColor.LocalPortFloodStraightThree

/-!
# The two ways a pentagon uses a position at a large face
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
variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}

/-- Orient the link edge towards the chosen position. -/
def BackSeat (R : Data H) (v q s : W) :=
  ∃ t, Corner R v t s ∧ Corner R t q s

omit [Finite W] [H.LocallyFinite] in
theorem BackSeat.unique {q : W} (a : BackSeat R v p s) (b : BackSeat R v q s) : p = q := by
  obtain ⟨t,c,d⟩ := a
  obtain ⟨u,l,r⟩ := b
  obtain rfl := corner_left_unique c l
  exact corner_left_unique d r

include geo in
theorem Belt.straight (b : Belt H v) (five : H.degree p = 5)
    (far : ¬CloseTwo H v p) (ball : ExceptBall H v 3 p) (near : ¬SmallBall H 3 p) :
    ∃ s, StraightThree H v s p := by
  by_contra miss
  apply near
  refine ⟨five.le.trans (by decide),fun x e => ⟨?_,fun s f => ⟨?_,fun y l => ?_⟩⟩⟩
  · exact (ball.step e).low (fun h => far (.inl (.inr (h ▸ e))))
  · exact ((ball.step e).step f).low (fun h => far (.inr ⟨x,e,h ▸ f⟩))
  apply Nat.le_of_not_gt
  intro hi
  have eq := (((ball.step e).step f).step l).here hi
  subst y
  have path := b.ray far five e f l
  exact miss ⟨s,x,path,path.next geo b far five e⟩

/-- A pentagon belongs to a seam at distance two, or to the
continuation of a single direction at distance three. -/
def Accounted (R : Data H) (v : W) :=
  ∀ p, H.degree p = 5 → ∃ s, Seat R v p s ∨ StraightThree H v s p

include geo in
theorem Belt.accounted (b : Belt H v) (high : 7 ≤ H.degree v)
    (major : ∀ a, 7 ≤ H.degree a → a = v)
    (close : ∀ p, H.degree p = 5 → ¬SmallBall H 3 p) :
    Accounted R v := by
  intro p five
  by_cases e : CloseTwo H v p
  · obtain ⟨s,h⟩ := seat_of_shared geo (b.near high five e)
    exact ⟨s,.inl h⟩
  obtain ⟨s,h⟩ := Belt.straight geo b five e (ExceptBall.of_global major) (close _ five)
  exact ⟨s,.inr h⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
