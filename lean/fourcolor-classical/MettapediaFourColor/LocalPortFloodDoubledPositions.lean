import MettapediaFourColor.LocalPortFloodOccupied

/-!
# Six positions carry both a seam pentagon and a straight continuation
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
variable [Fintype W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {v : W}

def DoubledPositions (H : SimpleGraph W) [H.LocallyFinite] (v : W)
    (seat : W → W → Prop) : Finset W :=
  (H.neighborFinset v).filter fun s =>
    (∃ q, H.degree q = 5 ∧ seat q s) ∧ (∃ p, H.degree p = 5 ∧ StraightThree H v s p)

include geo in
theorem double_count (b : Belt H v)
    (count : H.degree v + 6 ≤ (Finset.univ.filter fun p => H.degree p = 5).card)
    (seat : W → W → Prop) (next : ∀ q s, seat q s → H.Adj v s)
    (only : ∀ a c s, seat a s → seat c s → a = c)
    (cover : ∀ p, H.degree p = 5 → ∃ s, seat p s ∨ StraightThree H v s p) :
    6 ≤ (DoubledPositions H v seat).card := by
  let P := Finset.univ.filter fun p => H.degree p = 5
  rw [← card_neighborFinset_eq_degree] at count
  have n := occupied_both P (H.neighborFinset v) seat (fun p s => StraightThree H v s p)
    (fun p s _ m => by rw [mem_neighborFinset]; exact next p s m)
    (fun _ _ _ m => by rw [mem_neighborFinset]; exact m.choose_spec.1.edge.symm)
    only (fun _ _ _ => StraightThree.unique geo b)
    (fun p i => cover p (Finset.mem_filter.mp i).2) count
  simpa only [DoubledPositions,P,Finset.mem_filter,Finset.mem_univ,true_and] using n

include geo in
theorem Accounted.doubled (b : Belt H v) (cover : Accounted R v)
    (count : H.degree v + 6 ≤ (Finset.univ.filter fun p => H.degree p = 5).card) :
    6 ≤ (DoubledPositions H v (Seat R v)).card ∧
    6 ≤ (DoubledPositions H v (BackSeat R v)).card := by
  constructor
  · exact double_count geo b count _ (fun _ _ m => m.choose_spec.1.1)
      (fun _ _ _ => Seat.unique) cover
  refine double_count geo b count (BackSeat R v) ?_ (fun _ _ _ => BackSeat.unique) ?_
  · rintro q s ⟨t,c,d⟩
    exact c.2.1
  · intro p h
    obtain ⟨s,⟨t,c,d⟩|r⟩ := cover p h
    · exact ⟨t,.inl ⟨s,c,d⟩⟩
    exact ⟨s,.inr r⟩


end Flood

end
end FourColor.Augment.Local.Port.Height
