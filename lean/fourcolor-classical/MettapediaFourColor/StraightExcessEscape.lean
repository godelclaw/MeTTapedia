import MettapediaFourColor.StraightExcessSupply
import MettapediaFourColor.StraightIsolatedEscape

/-!
# Repair when the clustered high vertices cannot absorb the surplus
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


open Surround Surround.Incidence EvenWheelBoundaryReading
variable (six : CubicDualInternallySixConnected G)
include g six


open Surround.Pay.Angle.Isolated
theorem excess_tait (start : EraseLow H ∨ ¬CrowdedHigh H) (low : Excess.excess H < 432) :
    TaitColorable G := by
  by_contra fail
  exact low.not_ge (Excess.surplus (geometry D sph (unique_edges D sph g six.1) g six)
    (pair_checks D sph g six start fail) (strip_rules D sph g six start fail))

theorem excess_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (low : Excess.excess H < 432) :
    ∃ q, Better G r q :=
  gain_of_tait g state (excess_tait D sph g six (.inl (erase_single D sph g all)) low)

end
end Sphere
end FourColor.Augment.Local.Straight
