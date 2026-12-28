import MettapediaFourColor.StraightPoleSixField
import MettapediaFourColor.StraightPoleSameGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A request crossing to a hexagon improves the original state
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

include g geo in
theorem pushed_six_tait (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {a b} (hit : Push H a b) (db : (H).degree b = 6) : TaitColorable G := by
  obtain ⟨q,proper⟩ := six_field geo (multi_disks D sph uniq g geo)
    (fun {_ _} h => open_edge D sph g h all) hit db
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

variable (six : CubicDualInternallySixConnected G)
include g six in
theorem pushed_six_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    {a b} (hit : Push H a b) (db : (H).degree b = 6) : ∃ q, Better G r q := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact gain_of_tait g state (pushed_six_tait D sph shared g ok all hit db)

end
end Sphere
end FourColor.Augment.Local.Straight
