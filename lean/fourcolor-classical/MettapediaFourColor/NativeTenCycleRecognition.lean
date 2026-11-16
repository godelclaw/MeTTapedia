import MettapediaFourColor.NativeCycleCoordinates

/-!
# A native peeling layer is an induced actual ten-cycle

The old facial circuit supplies the ordered vertices and every cycle
edge. Boundary saturation excludes every extra ambient edge between
those vertices. The embedding therefore identifies the complete actual
row, without supplying any colouring or annular decomposition.
-/
namespace FourColor.NativeTenCycleRecognition

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter NativeTriangularDual NativeShoreGraphPatch
open PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

private theorem shore_fintype (cut : ExactSizedCyclicEdgeCut H 5) :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

def vertex (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f}) (ten : boundary.walk.length = 10)
    (i : Fin 10) : OrbitFace R := (NativeCycleCoordinates.vertex boundary.walk ten i).val

theorem vertex_injective (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f}) (ten : boundary.walk.length = 10) :
    Function.Injective (vertex rotation sphere degrees cut boundary ten) := by
  intro i j same
  exact NativeCycleCoordinates.injective boundary.walk ten boundary.cycle (Subtype.ext same)

theorem adjacent (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f}) (ten : boundary.walk.length = 10)
    (i : Fin 10) :
    (H).Adj (vertex rotation sphere degrees cut boundary ten i)
      (vertex rotation sphere degrees cut boundary ten (i+1)) :=
  NativeCycleCoordinates.adjacent boundary.walk ten i

include sphere degrees in
theorem induced (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10)
    (i j : Fin 10)
    (edge : (H).Adj (vertex rotation sphere degrees cut boundary ten i)
      (vertex rotation sphere degrees cut boundary ten j)) : j = i+1 ∨ j = i-1 := by
  let first := NativeCycleCoordinates.vertex boundary.walk ten i
  let second := NativeCycleCoordinates.vertex boundary.walk ten j
  have firstBoundary := BoundaryCycleNeighbours.support_boundary D _ boundary first
    (NativeCycleCoordinates.on_support boundary.walk ten i)
  have secondBoundary := BoundaryCycleNeighbours.support_boundary D _ boundary second
    (NativeCycleCoordinates.on_support boundary.walk ten j)
  rw [shore_fintype rotation sphere cut] at firstBoundary secondBoundary
  let internalEdge : (((H).induce {f | cut.side f}).induce
      (boundaryVertices (patchData D _ boundary).toRotationSystem : Set _)).edgeSet :=
    ⟨s(⟨first,firstBoundary⟩,⟨second,secondBoundary⟩),edge⟩
  have member := FiveCutLayerBoundary.no_hidden_boundary_edges rotation sphere degrees
    cut boundary large ten internalEdge
  change s(first, second) ∈ boundary.walk.edges at member
  exact NativeCycleCoordinates.neighbour_of_edge boundary.walk ten boundary.cycle i j member

theorem cycle_adjacent : ∀ i j : Fin 10,
    (cycleGraph 10).Adj i j ↔ j = i+1 ∨ j = i-1 := by decide +kernel

def embedding (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    cycleGraph 10 ↪g H where
  toFun := vertex rotation sphere degrees cut boundary ten
  inj' := vertex_injective rotation sphere degrees cut boundary ten
  map_rel_iff' := by
    intro i j
    rw [cycle_adjacent]
    constructor
    · exact induced rotation sphere degrees cut boundary large ten i j
    · rintro (rfl | rfl)
      · exact adjacent rotation sphere degrees cut boundary ten i
      · simpa using (adjacent rotation sphere degrees cut boundary ten (i-1)).symm

end
end FourColor.NativeTenCycleRecognition
