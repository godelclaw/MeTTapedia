import MettapediaFourColor.StraightPoleStripBalance
import MettapediaFourColor.StraightPoleStripStart
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A complete repair with pairwise disjoint large stars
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

theorem separate_stars_tait (sep : SeparateStars H) : TaitColorable G := by
  by_contra fail
  exact StripGuards.contradiction (geometry D sph (unique_edges D sph g six.1) g six)
    (strip_guards D sph g six sep fail)

theorem separate_stars_gain {r : V → F2} {U : Finset V}
    (state : Narrow G r U) (sep : SeparateStars H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (separate_stars_tait D sph g six sep)

end
end Sphere
end FourColor.Augment.Local.Straight
