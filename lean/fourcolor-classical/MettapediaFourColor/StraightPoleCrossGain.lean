import MettapediaFourColor.StraightPoleLoadRemaining
import MettapediaFourColor.StraightPoleCrossLoad

/-!
# Selecting the crossed pentagons before the Euler comparison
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


variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
include g six

theorem twelve_cross (fields : WheelFields H)
    (thin : Surround.Sparse H) (free : NoTriangle H) (fail : ¬TaitColorable G) :
    12 ≤ crossLoad H := by
  let ok := geometry D sph (unique_edges D sph g six.1) g six
  rw [← cross_load_eq ok (covered D sph g six fields fail) free]
  exact twelve_left D sph g six fields thin free fail

theorem cross_colour (clear : ¬CrowdedHigh H) (free : NoTriangle H)
    (small : crossLoad H < 12) : TaitColorable G := by
  by_contra no
  exact small.not_ge (twelve_cross D sph g six (fields_from_geometry D sph g six (.inl clear))
    (uncrowded_sparse D sph g six clear no) free no)

variable (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include size all

theorem cross_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : crossLoad H < 12) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact small.not_ge (twelve_cross D sph g six (wheel_fields D sph g all)
    (sparse D sph g six size all no) free no)

omit g six size all
def CrossRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem cross_iff : ResidualGain ↔ CrossRemaining := by
  rw [meeting_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet _ r U state
    exact solve K data sphere internal count geom all cover meet r U state
  intro rest W _ _ K _ data sphere internal count geom all cover meet r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet ?_ r U state)
  intro free
  exact le_of_not_gt fun t => no (cross_gain data sphere geom internal count all state.narrow free t)

theorem onePair_of_cross (h : CrossRemaining) : OnePair :=
  onePair_of_residual (cross_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
