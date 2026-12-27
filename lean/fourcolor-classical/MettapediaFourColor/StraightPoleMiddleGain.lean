import MettapediaFourColor.StraightPoleMiddleSupply
import MettapediaFourColor.StraightPoleHotGain
import MettapediaFourColor.StraightPoleFanGain
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Improvement without a close triangle or two adjacent middle vertices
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

theorem middle_tait (fields : WheelFields H)
    (thin : ¬TaitColorable G → Surround.Sparse H)
    (h : OpenRims H) : TaitColorable G := by
  by_contra no
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨v,a|a⟩ := middle_supply ok (covered D sph g six fields no) h (thin no)
    (direction_balance D sph g six)
  · exact no (seven_colour D sph g six fields ⟨v,a⟩)
  exact no (hot_tait D sph g six fields a)

theorem middle_colour (clear : ¬CrowdedHigh H) (h : OpenRims H) : TaitColorable G :=
  middle_tait D sph g six (fields_from_geometry D sph g six (.inl clear))
    (uncrowded_sparse D sph g six clear) h

variable (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include size all

theorem middle_gain (state : Narrow G r U) (h : OpenRims H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (middle_tait D sph g six (wheel_fields D sph g all)
    (sparse D sph g six size all) h)

theorem middle_forced (state : Narrow G r U) (no : ¬∃ q, Better G r q)
    (free : NoTriangle H) :
    ∃ v a b, 7 ≤ (H).degree v ∧ PartnerOf H v a ∧ PartnerOf H v b ∧ a ≠ b ∧
      MiddleEdge H v a b ∧ (∃ t : (H).Walk a b, t.length = 4) ∧
        ∀ t : (H).Walk a b, 4 ≤ t.length :=
  OpenRims.obstruction (fun h => no (middle_gain D sph g six size all state h)) free

end
end Sphere
end FourColor.Augment.Local.Straight
