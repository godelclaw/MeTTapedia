import MettapediaFourColor.LocalPortTernaryMiddle
import MettapediaFourColor.LocalPortMomentMass

/-!
# Recovering the hidden triangle from an actual edge opening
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

theorem sees_slot (i : Index n) (keep : i ≠ last n)
    (t : ℕ) (bound : t ≤ O.width i) :
    G.Adj (P i) (b (O.slot i t)) := by
  rw [read a geo d degree profile keep bound,
    L.read geo d degree profile a.order _ _ (by rwa [a.same _ keep])]
  have e := (WheelNeighborhood.around R (Layout.atPetal geo d degree i)
    (L.width i + 3 - t)).adj
  rw [WheelNeighborhood.around_fst] at e
  exact e

theorem missed_slot (h : Moment.Defect G d.fst H p) (i : Index n) (keep : i ≠ last n)
    (t : ℕ) (bound : t ≤ O.width i) :
    p (b (O.slot i t)) ≠ p (P i) := by
  have far : b (O.slot i t) ≠ d.fst := by
    rw [read a geo d degree profile keep bound]
    exact fun e => (L.outermost geo d degree profile a.order _).1 (.inl e)
  intro same
  rcases h.2 (sees_slot a geo d degree profile i keep t bound) same.symm with e|e
  · exact (petal_adjacent R d (-i)).ne e.1.symm
  exact far e.2

omit [NeZero k] [Finite V] [G.LocallyFinite] in
theorem missed_hub (h : Moment.Defect G d.fst H p)
    (inj : Function.Injective P) (i : Index n) (other : i ≠ last n) : p H ≠ p (P i) := by
  have far : P i ≠ H := mt (@inj _ _) other
  intro eq
  rcases h.2 (petal_adjacent R d (-i)) (h.1.trans eq) with e|e
  · exact far e.2
  exact (petal_adjacent R d _).ne e.1

end Arc
end
end FourColor.Augment.Local.Port.Wheel
