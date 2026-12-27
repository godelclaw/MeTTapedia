import MettapediaFourColor.StraightPoleLoopMap
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Reduced pieces with no triangle of sevens and no cycle of eights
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

open Surround Port.Wheel Port.Dual.Moment.Chamber
variable (six : CubicDualInternallySixConnected G)
include g six

theorem sparse_unless_loop (free : NoTriangle H) (clear : ¬EightLoop H)
    (no : ¬TaitColorable G) :
    Surround.Sparse H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply sparse_beyond ok (actual D sph shared g ok) free clear
  · intro e deg k nz L a prof
    exact arc_divides D sph shared g ok a e deg prof (by decide +kernel)
  rintro ⟨q,proper⟩
  exact no (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem forest_eights (free : NoTriangle H) (clear : ¬EightLoop H)
    (small : debtSix H < 72) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have fields := wheels_beyond ok (actual D sph shared g ok) free clear
  by_contra no
  exact small.not_ge (debt_needed D sph g six fields
    (sparse_unless_loop D sph g six free clear no) free no)

end
end Sphere
end FourColor.Augment.Local.Straight
