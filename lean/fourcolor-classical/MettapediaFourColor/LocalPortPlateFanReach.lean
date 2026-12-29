import MettapediaFourColor.LocalPortPlateShortFans
import MettapediaFourColor.LocalPortPlatePair
import MettapediaFourColor.StraightBranchReadLong
import MettapediaFourColor.StraightBranchReadBroad

/-!
# Reaching the five-neighbours of every supplied fan
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Straight.Surround.Hinge.Branch.Wide
open Junction

theorem Chart.near {h x : W} [Finite W] (a : Chart P R z)
    (geo : WheelGeometricDomain.Data R) (room : P.Boundary) (k : P.Joined)
    (blank : P.Blank) (pivot : z (P.base j) = h) (e : G.Adj h x) : contact R x := by
  obtain ⟨i,t⟩ := a.cover geo (pivot.symm ▸ e : G.Adj (z (P.base j)) x)
  exact ⟨P,z,blank,⟨room,k,.inl a⟩,_,t⟩

/-- A five next to a fan centre. The five may lie outside the chosen run. -/
def Beside (R : Data G) (x : W) :=
  ∃ h, G.Adj h x ∧ ∃ d : ℕ, G.degree h = d ∧ 6 ≤ d ∧ d ≤ 11 ∧
    ∃ _ : NeZero d, ∃ r : Fin d → W, RimAt R h r ∧
      ∀ i, i.val + 3 < d → G.degree (r i) = 5

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem beside_contact {x : W} (m : Beside R x) : contact R x := by
  obtain ⟨h,e,d,dh,lo,hi,_,r,o,f⟩ := m
  rcases (show d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨z,a,t⟩ := RowThree.supply geo dh o f
    exact a.near geo RowThree.room RowThree.joined RowThree.blank t e
  · obtain ⟨z,a,t⟩ := RowFour.supply geo dh o f
    exact a.near geo RowFour.room RowFour.joined RowFour.blank t e
  · obtain ⟨z,a,t⟩ := readFiveRun geo dh o
      (f 0 (by change 0+3 < 8; decide)) (f 1 (by change 1+3 < 8; decide))
      (f 2 (by change 2+3 < 8; decide)) (f 3 (by change 3+3 < 8; decide))
      (f 4 (by change 4+3 < 8; decide))
    exact a.near geo FiveRun.room FiveRun.connected
      ⟨_,FiveRun.cover,FiveRun.reach⟩ t e
  · obtain ⟨z,a,t⟩ := readSixRun geo dh o
      (f 0 (by change 0+3 < 9; decide)) (f 1 (by change 1+3 < 9; decide))
      (f 2 (by change 2+3 < 9; decide)) (f 3 (by change 3+3 < 9; decide))
      (f 4 (by change 4+3 < 9; decide)) (f 5 (by change 5+3 < 9; decide))
    exact a.near geo SixRun.room SixRun.connected
      ⟨_,SixRun.cover,SixRun.reach⟩ t e
  · obtain ⟨z,a,t⟩ := readSevenRun geo dh o
      (f 0 (by change 0+3 < 10; decide)) (f 1 (by change 1+3 < 10; decide))
      (f 2 (by change 2+3 < 10; decide)) (f 3 (by change 3+3 < 10; decide))
      (f 4 (by change 4+3 < 10; decide)) (f 5 (by change 5+3 < 10; decide))
      (f 6 (by change 6+3 < 10; decide))
    exact a.near geo SevenRun.room SevenRun.connected
      ⟨_,SevenRun.cover,SevenRun.reach⟩ t e
  · obtain ⟨z,a,t⟩ := readEightRun geo dh o
      (f 0 (by change 0+3 < 11; decide)) (f 1 (by change 1+3 < 11; decide))
      (f 2 (by change 2+3 < 11; decide)) (f 3 (by change 3+3 < 11; decide))
      (f 4 (by change 4+3 < 11; decide)) (f 5 (by change 5+3 < 11; decide))
      (f 6 (by change 6+3 < 11; decide)) (f 7 (by change 7+3 < 11; decide))
    exact a.near geo EightRun.room EightRun.connected
      ⟨_,EightRun.cover,EightRun.reach⟩ t e

theorem twin_contact {x : W} (m : Twins G x) : contact R x := by
  obtain ⟨z,h,b⟩ := Four.pinned geo m
  exact ⟨Four.frame,z,⟨_,Four.covers,Four.works⟩,
    ⟨Four.local_chart,Four.joined,.inl h⟩,_,b⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
