import MettapediaFourColor.StraightPoleSlotGain
import MettapediaFourColor.StraightPoleDeficitColour
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The remaining cases for the exposed gap reduction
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
  (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six size all

theorem deficit_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : Surround.deficit H < 72) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact small.not_ge (deficit_needed D sph g six (wheel_fields D sph g all)
    (arc_fields D sph g all) (sparse D sph g six size all no) free no)

theorem eight_middle_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : (middleDegrees H).card ≤ 8) : ∃ q, Better G r q :=
  deficit_gain D sph g six size all state free (eight_middle small)

omit g six size all

def ExposedRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    (NoTriangle (dual data sphere) → 72 ≤ debtSix (dual data sphere)) →
    SlotCondition (dual data sphere) →
    (NoTriangle (dual data sphere) → 72 ≤ Surround.deficit (dual data sphere)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem exposed_iff : ResidualGain ↔ ExposedRemaining := by
  rw [slot_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet cross bill due slot _ r U b
    exact solve K data sphere internal count geom all cover meet cross bill due slot r U b
  intro rest W _ _ K _ data sphere internal count geom all cover meet cross bill due slot r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet cross bill due slot ?_ r U state)
  intro free
  exact le_of_not_gt fun h =>
    no (deficit_gain data sphere geom internal count all state.narrow free h)

theorem onePair_of_exposed (h : ExposedRemaining) : OnePair :=
  onePair_of_residual (exposed_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
