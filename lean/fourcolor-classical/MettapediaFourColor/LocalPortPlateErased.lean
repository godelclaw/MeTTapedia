import MettapediaFourColor.LocalPortPlateEntry
import MettapediaFourColor.LocalPortFloodErase

/-!
# An entrance supplied by erasing one cell

An entrance list can read any subgraph of the chart away from j.
It can use a strict subset of the remaining interior cells. All of
its incidences must occur in the real chart, in contrast with the
cover condition on the exit list which must include every incidence.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Reads (P : Plate) (j : P.Cell) (entry : List (Pick P.k)) : Prop :=
  ∀ a ∈ entry, ∃ c : P.Cell, c.val = a.cell ∧ c ≠ j ∧
    (∀ i ∈ a.prior, ∃ d : P.Cell, d.val = i ∧ d ≠ j ∧ P.AtCell c (P.base d)) ∧
    ∀ t ∈ a.sites, P.AtCell c (P.rim t)

instance (P : Plate) (j : P.Cell) (entry : List (Pick P.k)) :
    Decidable (P.Reads j entry) := by unfold Reads; infer_instance

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  (geo : WheelGeometricDomain.Data R) (h : Chart P R z) (room : P.Boundary)
include geo h room

theorem Chart.enter (read : P.Reads j entry) {q : W → Ink}
    (field : ∀ ⦃x y⦄, G.Adj x y → x ≠ z (P.base j) → y ≠ z (P.base j) → q x ≠ q y) :
    Pick.Fills entry (q ∘ z ∘ P.rim) := by
  let p := fun i => if hi : i < P.n then q (z (P.base ⟨i,hi⟩)) else (0 : Ink)
  have pick (i : P.Cell) : p i.val = q (z (P.base i)) := dite_eq_left i.isLt
  have kept (c : P.Cell) (ne : c ≠ j) : z (P.base c) ≠ z (P.base j) :=
    (h.centres geo room).ne ne
  refine ⟨p, ?_⟩
  intro a ha
  obtain ⟨c, eq, ne, earlier, outer⟩ := read a ha
  rw [← eq, pick]
  constructor
  · intro i hi
    obtain ⟨d,rfl,dj,m⟩ := earlier i hi
    rw [pick]
    exact field (h.adj m) (kept _ ne) (kept _ dj)
  · intro t ht
    exact field (h.adj (outer t ht)) (kept _ ne) (fun e => h.outside geo room t ⟨j,e.symm⟩)

theorem Chart.route_erased (disk : Divides (P.chartGraph G z) (z ∘ P.rim))
    (erase : EraseLow G) (c : P.Cell) (high : 7 ≤ P.count c) (low : P.count j ≤ 6)
    (link : P.AtCell c (P.base j)) (read : P.Reads j entry) (cover : P.Covers exit)
    (repair : ∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w) :
    ∃ q f, Vertex.Proper (P.chartGraph G z) q ∧ Vertex.Route (P.chartGraph G z) q f ∧
      Vertex.Proper G f := by
  obtain ⟨q, field⟩ := erase (high.trans_eq (h.size c).symm)
    (h.adj link) ((h.size j).trans_le low)
  have ok : Vertex.Proper (P.chartGraph G z) q :=
    fun _ _ e => field e.2.2 (fun t => e.1 ⟨j,t.symm⟩) (fun t => e.2.1 ⟨j,t.symm⟩)
  obtain ⟨f, way, done⟩ := h.route geo room disk ok (possible _ _ cover)
    (repair _ (fun i => ok (h.sides geo room i)) (h.enter geo room read field))
  exact ⟨q, f, ok, way, done⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
