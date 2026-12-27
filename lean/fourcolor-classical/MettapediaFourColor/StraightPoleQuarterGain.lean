import MettapediaFourColor.StraightPoleCrossGain
import MettapediaFourColor.StraightPoleQuarterMap

/-!
# Four large contacts per bare pentagon give strict improvement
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

theorem forty_eight_needed (fields : WheelFields H)
    (free : NoTriangle H) (fail : ¬TaitColorable G) : 48 ≤ quarters H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact forty_eight ok (direction_balance D sph g six) (covered D sph g six fields fail)
    free (fun _ s => fail (fits_tait D sph shared g ok fields s))

theorem quarter_colour (space : Startable H) (free : NoTriangle H)
    (small : quarters H < 48) : TaitColorable G := by
  by_contra no
  exact small.not_ge (forty_eight_needed D sph g six
    (fields_from_geometry D sph g six space) free no)

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include all

theorem quarter_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : quarters H < 48) : ∃ q, Better G r q :=
  gain_of_tait g state (quarter_colour D sph g six (.inr (wheel_fields D sph g all)) free small)

theorem low_seven_gain (state : Narrow G r U)
    (free : NoTriangle H) (low : LowSeven H) : ∃ q, Better G r q :=
  quarter_gain D sph g six all state free (by rw [low.zero]; decide)

omit g six all

def QuarterRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem quarter_iff : ResidualGain ↔ QuarterRemaining := by
  rw [cross_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet cross _ r U state
    exact solve K data sphere internal count geom all cover meet cross r U state
  intro rest W _ _ K _ data sphere internal count geom all cover meet cross r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet cross ?_ r U state)
  intro free
  exact le_of_not_gt fun t => no (quarter_gain data sphere geom internal all state.narrow free t)

theorem onePair_of_quarters (h : QuarterRemaining) : OnePair :=
  onePair_of_residual (quarter_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
