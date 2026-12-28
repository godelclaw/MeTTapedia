import MettapediaFourColor.LocalPortArcDefect

/-!
# One actual defect fixes the three test colours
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


local notation "P" => (fun i : Index 0 => petal R d (-i))

theorem opening_word {p : V → Ink} (h : Moment.Defect G d.fst H p) (ok : Vertex.Proper E p)
    {t : V} (Q : Pocket E b 5 t) : opening (p ∘ put 5 t b) := by
  have inj : Function.Injective P := fun _ _ e =>
    neg_injective (petal_injective R d geo.cyclic degree e)
  have link : G.Adj (P 1) (P 2) :=
    (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by decide))
  have ne : p (P 1) ≠ p (P 2) := by
    intro eq
    rcases h.2 link eq with e|e
    · exact (petal_adjacent R d (-(1 : Index 0))).ne e.1.symm
    exact (petal_adjacent R d (-(2 : Index 0))).ne e.2.symm
  have left := missed_slot a geo d degree profile h 1 (by decide)
  have right := missed_slot a geo d degree profile h 2 (by decide)
  have near (j : Index 0) := missed_hub d h inj j
  refine ⟨p (P 1),p (P 2),p (b 5),ne,?_,?_,?_,?_,?_⟩
  · exact left 3 (by decide)
  · exact right 0 (by decide)
  · intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact near 1 (by decide)
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact left 2 (by decide)
  · intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact near 2 (by decide)
    · exact right 1 (by decide)
    · exact right 2 (by decide)
    · exact right 3 (by decide)
  intro i hi
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact ok (Q.ring 4)
  · exact (ok Q.edge).symm
  exact (ok (Q.ring 5)).symm

end Arc
end
end FourColor.Augment.Local.Port.Wheel
