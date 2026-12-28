import MettapediaFourColor.StraightPoleExposedGain
import MettapediaFourColor.StraightPoleMassColour
import MettapediaFourColor.StraightPoleRoom
import MettapediaFourColor.LocalPortFloodDivide

/-!
# A residual obstruction has at least four large vertices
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
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six all

theorem mass_gain (state : Narrow G r U)
    (small : 20 * (LargeFaces H).card < (Directions H).card + 40) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact small.not_ge (mass_needed D sph g six (wheel_fields D sph g all)
    (arc_fields D sph g all) no)

theorem three_gain (state : Narrow G r U)
    (few : (LargeFaces H).card ≤ 3) : ∃ q, Better G r q :=
  mass_gain D sph g six all state (room_lt (three_room few))

omit g six all

def MassRemaining : Prop :=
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
    (Directions (dual data sphere)).card + 40 ≤ 20 * (LargeFaces (dual data sphere)).card →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem mass_iff : ResidualGain ↔ MassRemaining := by
  rw [exposed_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet a bnd c cost d _ r U b
    exact solve K data sphere internal count geom all cover meet a bnd c cost d r U b
  intro rest W _ _ K _ data sphere internal count geom all cover meet a bnd c cost d r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet a bnd c cost d ?_ r U state)
  exact le_of_not_gt fun h => no (mass_gain data sphere geom internal all state.narrow h)

theorem onePair_of_mass (h : MassRemaining) : OnePair :=
  onePair_of_residual (mass_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
