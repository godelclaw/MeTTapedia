import MettapediaFourColor.NativeFivePortInterfaces
import MettapediaFourColor.NativeTenCycleDarts

/-!
# The physical row ports are the original cut darts

The outward row incidence is exactly the original outer cut dart. The
inward incidence is exactly the opposite of the original inner cut dart.
These equalities retain both endpoints and the old edge identity.
-/
namespace FourColor.NativeFivePortDarts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open L0NativeMinimumPerimeter NativeTriangularDual NativeShoreGraphPatch

noncomputable section
attribute [local instance] Classical.propDecidable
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
  (boundary : BoundaryCycle (data rotation sphere (NativeFiveSixDual.low degrees))
    {f | cut.side f}) (ten : boundary.walk.length = 10)

local notation "row" => NativeFivePortRoles.point rotation sphere degrees cut boundary ten
local notation "mask" => NativeFivePortRoles.mask rotation sphere degrees cut boundary ten

theorem row_kept (i : Fin 10) : cut.side (row i) :=
  (NativeCycleCoordinates.vertex boundary.walk ten i).property

theorem row_not_inside (i : Fin 10) :
    ¬ PlanePatchInwardCut.interiorSide D {f | cut.side f} boundary (row i) := by
  exact BoundaryCycleNeighbours.boundary_not_interior D _ boundary
    (NativeCycleCoordinates.vertex boundary.walk ten i)
    (BoundaryCycleNeighbours.support_boundary D _ boundary _
      (NativeCycleCoordinates.on_support boundary.walk ten i))

theorem outward (i : Fin 5) :
    NativeTenCycleDarts.nativeDart rotation sphere degrees cut boundary ten
      (.inr (FivePortLayerWitness.position (mask).val true i)) =
      (NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i).val.val := by
  let p := NativeFivePortInterfaces.outerPort rotation sphere degrees cut boundary ten i
  apply NativeTenCycleDarts.native_port_unique rotation sphere degrees cut boundary ten
    p.val.val _ (NativeFivePortInterfaces.outer_at rotation sphere degrees cut boundary ten i).symm
  intro j same
  apply p.property
  change cut.side p.val.val.snd
  rw [same]
  exact row_kept rotation sphere degrees cut boundary ten j

theorem inward (large : 6 ≤ Nat.card {f // cut.side f}) (i : Fin 5) :
    NativeTenCycleDarts.nativeDart rotation sphere degrees cut boundary ten
      (.inr (FivePortLayerWitness.position (mask).val false i)) =
      (NativeFivePortInterfaces.innerPort rotation sphere degrees
        cut boundary ten large i).val.val.symm := by
  let p := NativeFivePortInterfaces.innerPort rotation sphere degrees cut boundary ten large i
  apply NativeTenCycleDarts.native_port_unique rotation sphere degrees cut boundary ten
    p.val.val.symm _
    (NativeFivePortInterfaces.inner_at rotation sphere degrees cut boundary ten large i).symm
  intro j same
  exact row_not_inside rotation sphere degrees cut boundary ten j (same ▸ p.val.property)

end
end FourColor.NativeFivePortDarts
