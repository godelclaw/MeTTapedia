import MettapediaFourColor.LocalPortArcPocket

/-!
# Move an interior seam and restore the whole exposed wheel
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

/-- Both rounds of exchanges keep a single word, including the colour
of the visible petal at position zero. The turn uses one lift colour. -/
def Via (O : Layout n (s + 2)) (j : ℕ) :=
  ∀ w, Proper w → Reaches (Lift (atSlot j) (Reaches (Ready O))) w

theorem via_colour (i : Index n) {j : ℕ} (count : Row.count O.width i.val = j)
    (lo : 0 < j) (hi : j < s) (five : G.degree (z (L.start i)) = 5)
    (win : Via O j) (cut : Divides E b)
    {p : V → Ink} (hp : Vertex.Proper E p) :
    ∃ q, Vertex.Proper E q ∧ ∃ full : G.Coloring Color,
      ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  obtain ⟨t,P,left,right⟩ := pocket a geo d degree profile i count lo hi five
  obtain ⟨q,hq,fit⟩ := (can_reach cut).mp (P.apply cut left right hp win)
  exact ⟨q,hq,restore a geo d degree profile hq fit⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
