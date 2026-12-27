import MettapediaFourColor.LocalPortFloodDirectionCount

/-!
# One place per near pentagon, two per distant pentagon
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


variable [Fintype W]

omit [Finite W] in
include geo in
theorem seat_or_clear (wide : Belts H) (five : H.degree p = 5)
    (near : ¬SmallBall H 2 p) :
    1 ≤ ((Directions H).filter (UsesDirection R p)).card := by
  have found : ∃ v, 7 ≤ H.degree v ∧ CloseTwo H v p := by
    by_contra! h
    apply near
    refine ⟨by omega,fun i e => ⟨?_,fun j f => ?_⟩⟩
    · exact Nat.le_of_not_gt fun t => h i t (.inl (.inr e))
    exact Nat.le_of_not_gt fun t => h j t (.inr ⟨_,e,f⟩)
  obtain ⟨v,h,c⟩ := found
  obtain ⟨s,a⟩ := seat_of_shared geo ((wide v h).2.near h five c)
  exact Finset.card_pos.mpr ⟨⟨v,s⟩,
    Finset.mem_filter.mpr ⟨mem_directions.mpr ⟨h,a.choose_spec.1.1⟩,.inl a⟩⟩

def Unpaired (H : SimpleGraph W) [H.LocallyFinite] :=
  ∀ v s, 7 ≤ H.degree v → ¬PairedDirection H v s

omit [Fintype W] in
include geo in
theorem unique_approach (wide : Belts H) (sep : Unpaired H)
    (h : 7 ≤ H.degree v) (i : H.degree a = 5) (j : H.degree b = 5)
    (left : UsesDirection R a ⟨v, s⟩) (right : UsesDirection R b ⟨v, s⟩) : a = b := by
  have l := (wide v h).2
  have apart {x p} (n : H.degree x = 5) (m : H.degree p = 5)
      (u : Seat R v x s) (t : StraightThree H v s p) : False := by
    obtain ⟨y,e,f⟩ := t
    have d : x ≠ v := by rintro rfl; omega
    exact sep v s h ⟨y,p,x,e,f,m,n,Ray.seat geo e (l.first s e.edge.symm) (.inl u) d⟩
  rcases left with a'|a' <;> rcases right with b'|b'
  · exact Seat.unique a' b'
  · exact False.elim (apart i j a' b')
  · exact False.elim (apart j i b' a')
  exact StraightThree.unique geo l a' b'

end Flood

end
end FourColor.Augment.Local.Port.Height
