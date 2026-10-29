import MettapediaFourColor.FacialStripRerooting
import MettapediaFourColor.FacialHoleExamples

/-!
# Two native facial strip constructions

Only actual facial corners, degrees and new core edges are supplied.
The generic strip theorem recovers the complete cyclic stars and routing
geometry. The straight and bent spheres admit every core hole and every
proper field of the deleted graph. No colouring answers are supplied.
-/

namespace FourColor.FacialStripRoutingExamples

open Color SimpleGraph FacialStripRouting FacialHoleRouting FacialHoleExamples
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation

private theorem corner_of_next {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (rows : GraphRotationRows.Rows H) (outer : H.Dart) (c a b : W)
    (edge : H.Adj c a) (next : rows.next c a = b) :
    Corner (rows.rotation outer) c a b := by
  have other : H.Adj c b := next ▸ rows.next_adj edge
  refine ⟨edge,other,?_⟩
  apply Dart.ext
  exact Prod.ext rfl next

private theorem straight_corner (c a b : Fin 15) (edge : straight.Adj c a)
    (next : straightRows.next c a = b) : Corner straightRotation c a b :=
  corner_of_next straightRows _ c a b edge next

private theorem bent_corner (c a b : Fin 17) (edge : bent.Adj c a)
    (next : bentRows.next c a = b) : Corner bentRotation c a b :=
  corner_of_next bentRows _ c a b edge next

private theorem degree_of_rows {W : Type} [Fintype W]
    {H : SimpleGraph W} (rows : GraphRotationRows.Rows H)
    (v : W) (n : ℕ) (checked : (rows.star v).length = n) : H.degree v = n := by
  classical
  have same : H.degree v = @SimpleGraph.degree W H v (Subtype.fintype _) :=
    congrArg (@SimpleGraph.degree W H v) (Subsingleton.elim _ _)
  rw [same]
  exact (rows.degree v).trans checked

def straightRegion : Finset (Fin 15) := {9,11,10,13,12}
def straightConstruction : Chain straightRotation 13 12 straightRegion 9 11 3 := by
  let base : Chain straightRotation 13 12 {13,12} 13 12 0 :=
    .base (by decide +kernel)
  let first := Chain.attach base 10 (by decide +kernel)
    (Or.inl (straight_corner 10 13 12 (by decide +kernel) (by decide +kernel)))
    (Or.inr (degree_of_rows straightRows 10 6 (by decide +kernel)))
    (by decide +kernel) false
  let second := Chain.attach first 11 (by decide +kernel)
    (Or.inl (straight_corner 11 10 12 (by decide +kernel) (by decide +kernel)))
    (Or.inr (degree_of_rows straightRows 11 6 (by decide +kernel)))
    (by decide +kernel) true
  exact Chain.attach second 9 (by decide +kernel)
    (Or.inl (straight_corner 9 10 11 (by decide +kernel) (by decide +kernel)))
    (Or.inl (degree_of_rows straightRows 9 5 (by decide +kernel)))
    (by decide +kernel) false

theorem straight_region : ∀ v, v ∈ straightRegion ↔ v ∈ straightCore := by
  decide +kernel
theorem straight_card : straightRegion.card = 5 := straightConstruction.card

theorem straight_routes (hole : Fin 15) (mem : hole ∈ straightCore)
    (C : (FacialHoleExchange.Deleted straight hole).Coloring Color) :
    ∃ moves, moves ≤ 3 ∧ ∃ w : Witness {13,12} C moves,
      w.switches ≤ 4 ∧ ∀ v ∈ w.holes, v ∈ straightCore := by
  obtain ⟨m,bound,w,cost,kept⟩ := straightConstruction.route straight_triangular
    straight_cyclic straight_connected straight_planar hole ((straight_region hole).mpr mem) C
  exact ⟨m,bound,w,cost,fun v hv => (straight_region v).mp (kept v hv)⟩

theorem straight_frontier_routes (hole : Fin 15) (mem : hole ∈ straightCore)
    (C : (FacialHoleExchange.Deleted straight hole).Coloring Color) :
    ∃ moves, moves ≤ 3 ∧ ∃ w : Witness {9,11} C moves,
      w.switches ≤ 4 ∧ ∀ v ∈ w.holes, v ∈ straightCore := by
  obtain ⟨m,bound,w,cost,kept⟩ := straightConstruction.route_frontier
    (Or.inl (degree_of_rows straightRows 13 5 (by decide +kernel)))
    (Or.inr (degree_of_rows straightRows 12 6 (by decide +kernel)))
    straight_triangular straight_cyclic straight_connected straight_planar hole
    ((straight_region hole).mpr mem) C
  exact ⟨m,bound,w,cost,fun v hv => (straight_region v).mp (kept v hv)⟩

def bentRegion : Finset (Fin 17) := {10,12,13,11,15,14}
def bentConstruction : Chain bentRotation 15 14 bentRegion 10 12 4 := by
  let base : Chain bentRotation 15 14 {15,14} 15 14 0 :=
    .base (by decide +kernel)
  let first := Chain.attach base 11 (by decide +kernel)
    (Or.inl (bent_corner 11 15 14 (by decide +kernel) (by decide +kernel)))
    (Or.inr (degree_of_rows bentRows 11 6 (by decide +kernel)))
    (by decide +kernel) false
  let second := Chain.attach first 13 (by decide +kernel)
    (Or.inl (bent_corner 13 11 14 (by decide +kernel) (by decide +kernel)))
    (Or.inr (degree_of_rows bentRows 13 6 (by decide +kernel)))
    (by decide +kernel) true
  let third := Chain.attach second 12 (by decide +kernel)
    (Or.inl (bent_corner 12 11 13 (by decide +kernel) (by decide +kernel)))
    (Or.inr (degree_of_rows bentRows 12 6 (by decide +kernel)))
    (by decide +kernel) true
  exact Chain.attach third 10 (by decide +kernel)
    (Or.inl (bent_corner 10 11 12 (by decide +kernel) (by decide +kernel)))
    (Or.inl (degree_of_rows bentRows 10 5 (by decide +kernel)))
    (by decide +kernel) false

theorem bent_region : ∀ v, v ∈ bentRegion ↔ v ∈ bentCore := by decide +kernel
theorem bent_card : bentRegion.card = 6 := bentConstruction.card

theorem bent_routes (hole : Fin 17) (mem : hole ∈ bentCore)
    (C : (FacialHoleExchange.Deleted bent hole).Coloring Color) :
    ∃ moves, moves ≤ 4 ∧ ∃ w : Witness {15,14} C moves,
      w.switches ≤ 5 ∧ ∀ v ∈ w.holes, v ∈ bentCore := by
  obtain ⟨m,bound,w,cost,kept⟩ := bentConstruction.route bent_triangular
    bent_cyclic bent_connected bent_planar hole ((bent_region hole).mpr mem) C
  exact ⟨m,bound,w,cost,fun v hv => (bent_region v).mp (kept v hv)⟩

theorem bent_frontier_routes (hole : Fin 17) (mem : hole ∈ bentCore)
    (C : (FacialHoleExchange.Deleted bent hole).Coloring Color) :
    ∃ moves, moves ≤ 4 ∧ ∃ w : Witness {10,12} C moves,
      w.switches ≤ 5 ∧ ∀ v ∈ w.holes, v ∈ bentCore := by
  obtain ⟨m,bound,w,cost,kept⟩ := bentConstruction.route_frontier
    (Or.inl (degree_of_rows bentRows 15 5 (by decide +kernel)))
    (Or.inr (degree_of_rows bentRows 14 6 (by decide +kernel)))
    bent_triangular bent_cyclic bent_connected bent_planar hole ((bent_region hole).mpr mem) C
  exact ⟨m,bound,w,cost,fun v hv => (bent_region v).mp (kept v hv)⟩

end FourColor.FacialStripRoutingExamples
