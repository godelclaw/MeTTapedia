import MettapediaFourColor.StraightPoleCentreWeight

/-!
# A native repair from a rational cover of weight two
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Surround Port.Wheel
variable (six : CubicDualInternallySixConnected G)
include g six

theorem fractional_tait (erase : EraseLow H) (hub : Centre.Fractional H) : TaitColorable G := by
  by_contra fail
  have many : 9 ≤ (LargeFaces H).card := by
    by_contra! few
    exact fail (eight_large_tait D sph g six erase (by omega))
  exact Centre.need_more (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail) (fun t => fail (sole_turn_tait D sph g six erase t))
    many hub

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem fractional_gain (hub : Centre.Fractional H) : ∃ q, Better G r q :=
  gain_of_tait g state (fractional_tait D sph g six (erase_single D sph g all) hub)

end
end Sphere
end FourColor.Augment.Local.Straight
