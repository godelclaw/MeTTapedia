import MettapediaFourColor.StraightPoleThreeTait
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Residual improvement without a distance restriction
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

def SlotCondition {W : Type} [Fintype W] (K : SimpleGraph W) [K.LocallyFinite] :=
  (∑ v ∈ LargeFaces K, losses K v) + 120 ≤ 60 * (LargeFaces K).card ∧
  ((LargeFaces K).card ≤ 3 → ∃ v, Rich K v)

variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six all in
theorem slot_gain (state : Narrow G r U) (fail : ¬SlotCondition H) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  have fields := wheel_fields D sph g all
  exact fail ⟨cost_needed D sph g six fields no,
    fun few => require_rich D sph g six fields few no⟩

def SlotRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    (NoTriangle (dual data sphere) → 72 ≤ debtSix (dual data sphere)) →
    SlotCondition (dual data sphere) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem slot_iff : ResidualGain ↔ SlotRemaining := by
  rw [debt_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet cross bill due _ r U state
    exact solve K data sphere internal count geom all cover meet cross bill due r U state
  intro rest W _ _ K _ data sphere internal count geom all cover meet cross bill due r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet cross bill due ?_ r U state)
  exact Classical.byContradiction fun h =>
    no (slot_gain data sphere geom internal all state.narrow h)

theorem onePair_of_slots (h : SlotRemaining) : OnePair :=
  onePair_of_residual (slot_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
