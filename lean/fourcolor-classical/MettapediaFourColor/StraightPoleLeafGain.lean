import MettapediaFourColor.StraightPoleLeafDeficit
import MettapediaFourColor.StraightPoleNineLargeGain

/-!
# Gain from the pentagon payment shortfall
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

open Surround Port.Wheel Surround.EndCount

variable (six : CubicDualInternallySixConnected G)
include g six

theorem leaf_tait (erase : EraseLow H) (short : LeafPay.shortage H) : TaitColorable G := by
  by_contra fail
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have guard := guards_of_erase D sph g six erase fail
  exact LeafPay.deficit ok guard (quiet_of_erase D sph g six erase fail) short

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include all
variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
include state

theorem leaf_gain (short : LeafPay.shortage H) : ∃ q, Better G r q :=
  gain_of_tait g state (leaf_tait D sph g six (erase_single D sph g all) short)

/-- The count concerns distinct pentagons lying on a triangle of pentagons. -/
theorem triangle_gain (contact : LowContact H) (few : LeafPay.triangles H ≤ 32) :
    ∃ q, Better G r q :=
  leaf_gain D sph g six all state (LeafPay.thirty_two contact few)

end
end Sphere
end FourColor.Augment.Local.Straight
