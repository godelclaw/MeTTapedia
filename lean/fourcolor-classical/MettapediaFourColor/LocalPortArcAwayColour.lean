import MettapediaFourColor.LocalPortArcAway

/-!
# Restoring the middle seam after ordinary vertex erasure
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

theorem off_word {p : V → Ink} (h : Vertex.Proper (Moment.erase G (· = d.fst)) p) (ok : Vertex.Proper E p)
    {t : V} (Q : Pocket E b 5 t) : outerStart (p ∘ put 5 t b) := by
  have link : G.Adj (P 1) (P 2) :=
    (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by decide))
  have ne : p (P 1) ≠ p (P 2) := by
    exact h ⟨(petal_adjacent R d _).ne.symm,(petal_adjacent R d _).ne.symm,link⟩
  have left := off_slot a geo d degree profile h 1 (by decide)
  have right := off_slot a geo d degree profile h 2 (by decide)
  refine ⟨p (P 1),p (P 2),p (b 5),ne,?_,?_,?_,?_,?_⟩
  · exact left 3 (by decide)
  · exact right 0 (by decide)
  · intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact left 0 (by decide)
    · exact left 1 (by decide)
    · exact left 2 (by decide)
  · intro i hi
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact right 1 (by decide)
    · exact right 2 (by decide)
    · exact right 3 (by decide)
  intro i hi
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact ok (Q.ring 4)
  · exact (ok Q.edge).symm
  exact (ok (Q.ring 5)).symm


theorem off_colour (five : G.degree (z (L.start 2)) = 5)
    (cut : Divides E b) {p : V → Ink} (h : Vertex.Proper (Moment.erase G (· = d.fst)) p) :
    ∃ q, Vertex.Proper E q ∧ ∃ full : G.Coloring Color,
      ∀ v, ¬ hidden G d.fst H v → palette (full v) = q v := by
  have hide : hidden G d.fst H d.fst :=
    ⟨.inl rfl,(petal_adjacent R d _).ne⟩
  have hp : Vertex.Proper E p := fun i j e =>
    h ⟨fun eq => e.1 (eq.symm ▸ hide),fun eq => e.2.1 (eq.symm ▸ hide),e.2.2⟩
  obtain ⟨t,Q,left,right⟩ := pocket a geo d degree profile 2 (j := 4) rfl
    (by decide) (by decide) five
  have outside := restrict hp (b 5)
  have legal : Proper (p ∘ put 5 t b) := fun i => outside (Q.outside left right i)
  obtain ⟨q,hq,fit⟩ := (can_reach cut).mp
    (Q.can.mp ((can_reach (Q.move cut)).mp ⟨p,outside,
      outer_via _ legal (off_word a geo d degree profile h hp Q)⟩))
  exact ⟨q,hq,restore a geo d degree profile hq fit⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel
