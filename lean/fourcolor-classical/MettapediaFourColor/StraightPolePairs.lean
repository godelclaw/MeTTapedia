import MettapediaFourColor.StraightPoleArcSparse
import MettapediaFourColor.StraightPoleFork
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Colouring with isolated pairs of arbitrarily large faces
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

theorem uncrowded_sparse (clear : ¬CrowdedHigh H) (no : ¬TaitColorable G) :
    Surround.Sparse H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply sparse_of_clear ok (actual D sph shared g ok) clear
  · intro e deg k nz L a prof
    exact arc_divides D sph shared g ok a e deg prof (by decide +kernel)
  rintro ⟨q,proper⟩
  exact no (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

/-- Each face of length at least seven may have one other such face
within three dual steps. There is no bound on the number of pairs. -/
theorem paired_colour (pairs : PairedOnly H) : TaitColorable G := by
  have clear := not_crowded pairs
  exact paired_tait D sph g six (fields_from_geometry D sph g six (.inl clear))
    pairs (uncrowded_sparse D sph g six clear)

end
end Sphere
end FourColor.Augment.Local.Straight
