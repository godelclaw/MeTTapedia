import Mettapedia.GraphTheory.FourColor.CDLFlow
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCycleSpace
import Mettapedia.GraphTheory.FourColor.RotationConservedFacePotential
import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphTaitBridge

/-! # Transport of conservation from graph edges to rotation systems -/

namespace FourColor.MinimalSingletonContract
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open RotationConservedFacePotential

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G)

/-- The graph and rotation conservation laws sum the same incident edges. -/
theorem conserved_of_graph_flow (field : G.edgeSet → Mettapedia.GraphTheory.FourColor.Color)
    (flow : IsGraphFlow G field) : Conserved original.toRotationSystem field := by
  intro v
  have incident : original.toRotationSystem.incidentEdges v = incidentEdgeFinset G v := by
    ext e
    rw [GoertzelV24OrbitFaceCycleSpace.mem_toRotationSystem_incidentEdges_iff]
    simp [incidentEdgeFinset]
  change ∑ e ∈ original.toRotationSystem.incidentEdges v, field e = 0
  rw [incident]
  exact flow v

end FourColor.MinimalSingletonContract
