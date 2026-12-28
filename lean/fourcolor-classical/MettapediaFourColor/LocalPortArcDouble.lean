import MettapediaFourColor.LocalPortArcMove
import MettapediaFourColor.LocalPortRimApart

/-!
# Two movable seams in an exposed wheel
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc
open RimStep

variable {O : Layout n (s + 2)} {L : Layout n k} (a : Align O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last n))
local notation "b" => shrink (s := s) H z

local notation "E" => graph G d.fst H

open PhysicalKempeBoundary

def DoubleVia (O : Layout n (s + 2)) (j m : ℕ) :=
  ∀ w, Proper w → Reaches (Lift (atSlot m) (Reaches (Lift (atSlot j) (Reaches (Ready O))))) w

theorem double_colour (i l : Index n) {j m : ℕ}
    (c : Row.count O.width i.val = j) (f : Row.count O.width l.val = m)
    (lo : 0 < j) (hi : j < s) (lo' : 0 < m) (hi' : m < s)
    (gap : RimStep.Apart (atSlot (s := s) j) (atSlot m))
    (five : G.degree (z (L.start i)) = 5) (endFive : G.degree (z (L.start l)) = 5)
    (win : DoubleVia O j m) (cut : Divides E b)
    {p : V → Ink} (hp : Vertex.Proper E p) :
    ∃ q, Vertex.Proper E q ∧ ∃ full : G.Coloring Color,
      ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  obtain ⟨t,P,left,right⟩ := pocket a geo d degree profile i c lo hi five
  obtain ⟨u,Q,prev,next⟩ := pocket a geo d degree profile l f lo' hi' endFive
  obtain ⟨q,hq,fit⟩ := (can_reach cut).mp (Pocket.both
    (distinct a geo d degree profile) gap P Q left right prev next cut hp win)
  exact ⟨q,hq,restore a geo d degree profile hq fit⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
