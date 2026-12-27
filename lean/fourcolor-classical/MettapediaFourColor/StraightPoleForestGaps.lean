import MettapediaFourColor.StraightPoleLoadGain
import MettapediaFourColor.StraightPoleFewGaps

/-!
# The obstruction on a forest of large vertices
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


open Port.Wheel Surround
variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)

include g six

theorem forest_gaps (tree : Surround.Acyclic H)
    (room : (∑ v ∈ LargeFaces H, loadAt H v) < 12) : TaitColorable G := by
  by_contra no
  have fields := fields_from_geometry D sph g six (.inl tree.clear)
  have cov := covered D sph g six fields no
  have ok := geometry D sph (unique_edges D sph g six.1) g six
  have bound := twelve_left D sph g six fields
    (uncrowded_sparse D sph g six tree.clear no) tree.short.free no
  rw [remaining,holes_empty ok cov tree.short,Finset.card_empty,Nat.zero_add] at bound
  exact room.not_ge bound

end
end Sphere
end FourColor.Augment.Local.Straight
