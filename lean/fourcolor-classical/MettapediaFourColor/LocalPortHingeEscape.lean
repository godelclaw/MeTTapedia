import MettapediaFourColor.LocalPortHingeBend

/-!
# Escape at a six next to the triple

The six can relay the strict increase to a seam which is not
adjacent to the centre. If the seam has degree five it leads
immediately back to the triple, so the class must finish.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

structure Relay (R : Data G) (S : W → Prop) (h : W) (J Y : Fin 7 → W)
    (i j : Fin 7) : Prop where
  turn : Turn R S h J Y
  first : ∀ k : Fin 7, k.val < 3 → G.degree (J k) = 5
  l : Thin G S (J 4)
  m : Thin G S (J 5)
  side : i = 3 ∧ j = 3 ∨ i = 6 ∧ j = 0
  free : S (J i)
  six : G.degree (J i) = 6

namespace Relay
variable {i j : Fin 7} (c : Relay R S h J Y i j)
include c

theorem edge : G.Adj (J i) (Y j) := by
  apply (c.turn.row.wheel.link i j).mpr
  rcases c.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [.inr rfl,.inl rfl]

theorem back (t : Thin G S (Y j)) :
    Lead R S (dart c.edge) (dart (c.turn.row.wheel.spoke 1)) := by
  have thin (k : Fin 7) (small : k.val < 3) : Thin G S (J k) :=
    ⟨c.turn.run k small,c.first k small⟩
  have a := c.edge
  have w := c.turn.row.wheel
  rcases c.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have l : G.Adj (Y 3) (J 2) := ((w.link 2 3).mpr (.inl rfl)).symm
    exact (same t (thin 2 (by decide)) l a l).trans
      (same (thin 2 (by decide)) (thin 1 (by decide)) (w.next 1).symm l (w.spoke 1))
  have l : G.Adj (Y 0) (J 0) := ((w.link 0 0).mpr (.inr rfl)).symm
  exact (same t (thin 0 (by decide)) l a l).trans
    (same (thin 0 (by decide)) (thin 1 (by decide)) (w.next 0) l (w.spoke 1))

theorem grow [Fintype W] [DecidableEq W] (d : Blocked R S P) :
    5 * count P G h (J 1) ≤ 4 * count P G (J i) (Y j) :=
  c.turn.outside d c.l c.m i j c.side c.free c.six c.first

theorem advance [Fintype W] [DecidableEq W] (atlas : Atlas R)
    (start : Defect G h (J 1) p) :
    let P := Vertex.Route (erase G S) p
    ∃ q, P q ∧ (Vertex.Proper G q ∨
      count P G h (J 1) < count P G (J i) (Y j) ∧ Defect G (J i) (Y j) q) := by
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,t,u⟩ := done
    exact ⟨q,t,.inl u⟩
  have d : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => done ⟨q,r,ok⟩⟩
  have pos : 0 < count P G h (J 1) := counted.mpr ⟨p,start,.refl⟩
  have inc : count P G h (J 1) < count P G (J i) (Y j) := by
    have := c.grow d
    omega
  obtain ⟨q,ok,t⟩ := counted.mp (pos.trans inc)
  exact ⟨q,t,.inr ⟨inc,ok⟩⟩

theorem escape [Finite W] (atlas : Atlas R)
    (backward : Lead R S (dart c.edge) (dart (c.turn.row.wheel.spoke 1)))
    (start : Defect G h (J 1) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra fail
  have d : Blocked R S (Vertex.Route (erase G S) p) :=
    ⟨atlas,.orbit _ p,fun q r ok => fail ⟨q,r,ok⟩⟩
  obtain ⟨q,t,e|⟨inc,_⟩⟩ := c.advance atlas start
  · exact fail ⟨q,t,e⟩
  exact (backward.compare d).not_gt inc

theorem colour [Finite W] (atlas : Atlas R) (t : Thin G S (Y j))
    (start : Defect G h (J 1) p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q :=
  c.escape atlas (c.back t) start

end Relay
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
