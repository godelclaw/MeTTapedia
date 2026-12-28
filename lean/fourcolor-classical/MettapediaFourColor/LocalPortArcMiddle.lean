import MettapediaFourColor.LocalPortArcOpening

/-!
# Restore the middle seam and then the original map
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
variable {k : ℕ} [NeZero k]
namespace Arc
open RimStep

open Parallel.Ternary
variable {L : Layout 0 k} (a : Align runFive L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = 0 + 5)
  (profile : ∀ i : Index 0, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.order
local notation "H" => petal R d (-(last 0))
local notation "b" => shrink (s := 8) H z

local notation "E" => graph G d.fst H

open PhysicalKempeBoundary


theorem middle_colour (five : G.degree (z (L.start 2)) = 5)
    (cut : Divides E b) {p : V → Ink} (h : Moment.Defect G d.fst H p) :
    ∃ q, Vertex.Proper E q ∧ ∃ full : G.Coloring Color,
      ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  have hide : hidden G d.fst H d.fst :=
    ⟨.inl rfl,(petal_adjacent R d _).ne⟩
  have hp : Vertex.Proper E p := h.outside hide (fun _ _ => rfl)
  obtain ⟨t,P,left,right⟩ := pocket a geo d degree profile 2 (j := 4) rfl
    (by decide) (by decide) five
  have outside := restrict hp (b 5)
  have legal : Proper (p ∘ put 5 t b) := fun i => outside (P.outside left right i)
  obtain ⟨q,hq,fit⟩ := (can_reach cut).mp
    (P.can.mp ((can_reach (P.move cut)).mp ⟨p,outside,
      middle_via _ legal (opening_word a geo d degree profile h hp P)⟩))
  exact ⟨q,hq,restore a geo d degree profile hq fit⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
