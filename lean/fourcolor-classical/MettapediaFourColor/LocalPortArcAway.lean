import MettapediaFourColor.LocalPortArcDefect
import MettapediaFourColor.LocalPortMomentMass

/-!
# Slots read from a colouring away from the hub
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


local notation "P" => (fun i : Index n => petal R d (-i))
variable {p : V → Ink}

theorem off_slot (h : Vertex.Proper (Moment.erase G (· = d.fst)) p) (i : Index n) (keep : i ≠ last n)
    (t : ℕ) (bound : t ≤ O.width i) :
    p (b (O.slot i t)) ≠ p (P i) := by
  have far : b (O.slot i t) ≠ d.fst := by
    rw [read a geo d degree profile keep bound]
    exact fun e => (L.outermost geo d degree profile a.order _).1 (.inl e)
  exact (h ⟨(petal_adjacent R d (-i)).ne.symm,far,sees_slot a geo d degree profile i keep t bound⟩).symm

end Arc
end
end FourColor.Augment.Local.Port.Wheel
