import MettapediaFourColor.WheelGeometricDomain

/-!
# Wheel recognition with filling supplied only through the selected hub

Short-cycle geometry and minimum degree concern the whole actual graph.
The five-cycle premise is local to the chosen hub. It is precisely the
condition used when an alleged edge between retained hats forms a cycle
through that hub. Global geometric domains specialize to this interface.
-/
namespace FourColor.LocalWheelDomain

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

structure Data (rotation : SimpleGraphDartRotation.Data G) (hub : V) : Prop where
  cyclic : rotation.IsVertexwiseCyclic
  triangular : Triangular rotation
  triangle_facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
    Corner rotation a b c ∨ Corner rotation a c b
  four_cycle_chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
    a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e
  five_filling : ∀ cycle : cycleGraph 5 ↪g G, (∃ i, cycle i = hub) →
    ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (cycle i)
  minimum_degree : ∀ v, 5 ≤ G.degree v

theorem ofGlobal (rotation : SimpleGraphDartRotation.Data G)
    (geometry : WheelGeometricDomain.Data rotation) (hub : V) : Data rotation hub where
  cyclic := geometry.cyclic
  triangular := geometry.triangular
  triangle_facial := geometry.triangle_facial
  four_cycle_chord := geometry.four_cycle_chord
  five_filling := fun cycle _ => geometry.five_filling cycle
  minimum_degree := geometry.minimum_degree

end FourColor.LocalWheelDomain
