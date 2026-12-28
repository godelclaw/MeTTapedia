import MettapediaFourColor.LocalPortMultiArcDefect
import MettapediaFourColor.LocalPortMomentMass

/-!
# A colouring away from the hub gives both arms
-/
namespace FourColor.Augment.Local.Port.Wheel.MultiArc
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast RimStep PhysicalKempeBoundary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k] [NeZero s]
variable {keep : Index n → Bool} {O : Layout n s} {L : Layout n k}
  (a : Align keep O L)
  {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)

local notation "z" => L.z geo d degree profile a.full
local notation "b" => boundary a geo d degree profile
local notation "E" => graph keep R d

open Parallel.Ternary
local notation "P" => (fun i : Index n => petal R d (-i))
variable {p : V → Ink}

theorem off_slot (h : Vertex.Proper (Moment.erase G (· = d.fst)) p)
    (i : Index n) (skip : keep i = false) (t : ℕ) (bound : t ≤ O.width i) :
    p (b (O.slot i t)) ≠ p (P i) := by
  rw [read a geo d degree profile skip bound]
  have far : z (L.slot i t) ≠ d.fst :=
    fun e => (L.outermost geo d degree profile a.full _).1 (.inl e)
  have link : G.Adj (P i) (z (L.slot i t)) := by
    rw [L.read geo d degree profile a.full _ _ (by rwa [a.same _ skip])]
    have e := (WheelNeighborhood.around R (Layout.atPetal geo d degree i)
      (L.width i + 3 - t)).adj
    rw [WheelNeighborhood.around_fst] at e
    exact e
  exact (h ⟨(petal_adjacent R d (-i)).ne.symm,far,link⟩).symm

omit [NeZero k] [NeZero s] in
include degree geo in
theorem off_next (h : Vertex.Proper (Moment.erase G (· = d.fst)) p)
    (i : Index n) : p (P i) ≠ p (P (i+1)) := by
  have link : G.Adj (P i) (P (i+1)) :=
    (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  exact h ⟨(petal_adjacent R d (-i)).ne.symm,(petal_adjacent R d (-(i+1))).ne.symm,link⟩

end
end FourColor.Augment.Local.Port.Wheel.MultiArc
