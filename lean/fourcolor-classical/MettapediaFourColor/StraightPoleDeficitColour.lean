import MettapediaFourColor.StraightPoleFlankedTait
import MettapediaFourColor.StraightPolePaidTotal
import MettapediaFourColor.StraightPoleHotGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Exclude an exposed gap and bound the deficit on a spherical dual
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

open Port.Wheel Surround Port.Dual.Moment.Chamber
variable (six : CubicDualInternallySixConnected G)
include g six

theorem deficit_needed (fields : WheelFields H) (arcs : ArcFields H)
    (thin : Surround.Sparse H) (free : NoTriangle H) (fail : ¬TaitColorable G) :
    72 ≤ Surround.deficit H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have cov := covered D sph g six fields fail
  refine paid_total ok (direction_balance D sph g six) cov thin free ?_ ?_
    (fun _ s => fail (fits_tait D sph shared g ok fields s))
    (fun _ s => fail (hot_tait D sph g six fields s))
  · intro v p y q high vp vy vq yp yq ne dp dy dq
    apply fail
    exact flanked_tait D sph g six arcs vp vy vq yp yq ne dp dy dq
      (fun _ => gap_lone ok cov (free v high) vp vy vq yp yq ne dp dy dq)
  rintro v high hot ⟨w,e,large⟩
  exact fail (touching_tait D sph shared g ok fields cov thin high (free v high) e large hot)

theorem deficit_colour (free : NoTriangle H) (clear : ¬EightLoop H)
    (small : Surround.deficit H < 72) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have field := actual D sph shared g ok
  have arcs : ArcFields H := fun _ _ e => arc_beyond ok field free clear e
  by_contra no
  exact small.not_ge (deficit_needed D sph g six (wheels_beyond ok field free clear)
    arcs (sparse_unless_loop D sph g six free clear no) free no)

end
end Sphere
end FourColor.Augment.Local.Straight
