import MettapediaFourColor.StraightPoleDispersed
import MettapediaFourColor.StraightPoleSpanning

/-!
# A residual obstruction needs three separated large vertices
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

theorem packing_gain (state : Narrow G r U) (small : TwoIndependent H (sparseLarge H)) :
    ∃ q, Better G r q := by
  apply dispersed_gain D sph g six all state
  exact lt_of_le_of_lt ((sparse_bill H).trans (bill_packed small)) (by decide)

omit g six all

def PackingRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    ∀ (conn : CubicDualInternallySixConnected K), 20 ≤ Fintype.card W → ∀ (geom : Geometry K),
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    (NoTriangle (dual data sphere) → 72 ≤ debtSix (dual data sphere)) →
    SlotCondition (dual data sphere) →
    (NoTriangle (dual data sphere) → 72 ≤ Surround.deficit (dual data sphere)) →
    (Directions (dual data sphere)).card + 40 ≤ 20 * (LargeFaces (dual data sphere)).card →
    6 ≤ (LargeFaces (dual data sphere)).card →
    120 ≤ rimCapacity (dual data sphere) →
    ¬ HasWindow (Port.Height.Flood.turn data sphere (unique_edges data sphere geom conn.1)) →
    (∃ t ⊆ sparseLarge (dual data sphere), Separate (dual data sphere) t ∧ 3 ≤ t.card) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem packing_iff : ResidualGain ↔ PackingRemaining := by
  rw [dispersed_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet a b c d e f n bill shut _ r U q
    exact solve K data sphere internal count geom all cover meet a b c d e f n bill shut r U q
  intro rest W _ _ K _ data sphere internal count geom all cover meet a b c d e f n bill shut r U state
  exact rest K data sphere internal count geom all cover meet a b c d e f n bill shut
    (sparse_packing bill) r U state

theorem onePair_of_packing (h : PackingRemaining) : OnePair :=
  onePair_of_residual (packing_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
