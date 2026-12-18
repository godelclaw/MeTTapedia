import MettapediaFourColor.AugmentCut
import MettapediaFourColor.AugmentSupply
import Mettapedia.GraphTheory.FiniteDegree

/-! # Transport cubic degree to the incident-edge presentation -/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor

theorem Geometry.incidentDegree {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (g : Geometry G) (v : V) :
    G.degree v = 3 :=
  (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v)

theorem Geometry.triples {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (g : Geometry G) :
    HasCubicIncidentEdgeTriples G :=
  hasCubicIncidentEdgeTriples_of_degree_eq_three
    (fun v => (SimpleGraph.degree_instance_independent v _ _).trans (g.cubic v))

end FourColor.Augment
