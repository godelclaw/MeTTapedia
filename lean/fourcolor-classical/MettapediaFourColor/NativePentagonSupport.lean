import MettapediaFourColor.NativePentagonBoundary
import MettapediaFourColor.NativeTenCycleDarts
import MettapediaFourColor.FiveCycleCapGeometry

/-!
# Native five-vertex terminals supply joint boundary support

The actual pentagonal shore constructs the complete cap incidence map.
Its five supported types have complete original retained-dart witnesses,
in every physical ordering of the five original crossing edges.
-/
namespace FourColor.NativePentagonSupport

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeTriangularDual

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

local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere

variable (cut : ExactSizedCyclicEdgeCut (graph rotation sphere) 5)
  (small : Nat.card {f // cut.side f} = 5)

def geometry (boundary : BoundaryCycle D {f | cut.side f}) :
    FiveCycleCapGeometry.Geometry D cut.side where
  vertices := NativePentagonBoundary.vertices rotation sphere degrees cut boundary small
  ports := NativePentagonBoundary.order rotation sphere degrees cut boundary small
  ports_at := NativePentagonBoundary.order_at rotation sphere degrees cut boundary small
  adjacent := NativePentagonBoundary.adjacent rotation sphere degrees cut boundary small
  degree v _ := NativeTenCycleDarts.regular rotation sphere degrees v

include small in
theorem terminal (order : Fin 5 ≃ BoundaryDart (D).toRotationSystem cut.side) :
    5 ≤ (FivePortSideSupport.kinds (D).toRotationSystem cut.side order).card := by
  obtain ⟨⟨boundary⟩,_⟩ := NativeFiveCutBoundaries.boundaries_of_matching
    rotation sphere degrees cut (ExactFivePeeling.matching rotation sphere degrees cut)
  exact (geometry rotation sphere degrees cut small boundary).realization.cardinality order

end
end FourColor.NativePentagonSupport
