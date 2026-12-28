import MettapediaFourColor.StraightPoleMixedCover
import MettapediaFourColor.StraightPoleFiveSparse
import MettapediaFourColor.StraightPoleNineLargeGain
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleSoleGain

/-!
# A native improvement from mixed neighbourhood covers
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

theorem uncovered_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ¬Balance.MixedCover H :=
  Balance.no_cover (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail) (fun t => fail (sole_turn_tait D sph g six erase t))
    (quiet_of_erase D sph g six erase fail)

theorem mixed_tait (erase : EraseLow H) (cover : Balance.MixedCover H) :
    TaitColorable G := by
  by_contra fail
  exact uncovered_of_failure D sph g six erase fail cover

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem mixed_gain (cover : Balance.MixedCover H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (mixed_tait D sph g six (erase_single D sph g all) cover)

end
end Sphere
end FourColor.Augment.Local.Straight
