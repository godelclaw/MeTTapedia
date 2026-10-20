import MettapediaFourColor.WheelHatReading
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Geometric hypotheses for matched-wheel recognition

These conditions concern the actual simple graph and its cyclic
spherical rotation: facial triangles, chorded four-cycles, the filling of
induced five-cycles and minimum degree. They contain neither a colouring
nor a successful-repair or minimal-counterexample field. The classical
reference domain supplies these facts in a separate final adapter.
-/

namespace FourColor.WheelGeometricDomain

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

structure Data (rotation : SimpleGraphDartRotation.Data G) : Prop where
  cyclic : rotation.IsVertexwiseCyclic
  triangular : Triangular rotation
  triangle_facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
    Corner rotation a b c ∨ Corner rotation a c b
  four_cycle_chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
    a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e
  five_filling : ∀ cycle : cycleGraph 5 ↪g G,
    ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i)
  minimum_degree : ∀ v, 5 ≤ G.degree v

end FourColor.WheelGeometricDomain
