import MettapediaFourColor.StraightPoleThreeWheels
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A triangle of sevens does not prevent a complete colouring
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

theorem require_rich (fields : WheelFields H)
    (few : (LargeFaces H).card ≤ 3) (fail : ¬TaitColorable G) : ∃ v, Rich H v := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact three_rich ok (covered D sph g six fields fail) (direction_balance D sph g six)
    (fun _ s => fail (fits_tait D sph shared g ok fields s)) few

theorem three_tait (low : ∀ a, (H).degree a ≤ 7)
    (few : (LargeFaces H).card ≤ 3) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have fields := three_wheels ok (actual D sph shared g ok) low few
  by_contra no
  obtain ⟨v,h⟩ := require_rich D sph g six fields few no
  exact (low v).not_gt h.1

theorem cost_needed (fields : WheelFields H) (fail : ¬TaitColorable G) :
    (∑ v ∈ LargeFaces H, losses H v) + 120 ≤ 60 * (LargeFaces H).card :=
  loss_budget (geometry D sph (unique_edges D sph g six.1) g six)
    (covered D sph g six fields fail) (direction_balance D sph g six)

end
end Sphere
end FourColor.Augment.Local.Straight
