import MettapediaFourColor.StraightPoleCapacityNeeded

/-!
# A residual obstruction needs a dispersed set of large vertices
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

theorem dispersed_gain (state : Narrow G r U) (low : rimCapacity H < 120) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact low.not_ge (rimCapacity_needed D sph g six (low_open_single D sph g all)
    (low_of_wheels (wheel_fields D sph g all)) (low_of_arcs (arc_fields D sph g all)) no)

theorem sparse_gain (state : Narrow G r U) (few : (sparseLarge H).card ≤ 5) :
    ∃ q, Better G r q := by
  apply dispersed_gain D sph g six all state
  have := rimCapacity_limit H
  omega

theorem clustered_gain (state : Narrow G r U) (few : (sparseLarge H).card ≤ 7)
    (pairs : ∀ i ∈ LargeFaces H, 2 ≤ largeDegree H i) : ∃ q, Better G r q := by
  apply dispersed_gain D sph g six all state
  have := rimCapacity_of_pairs H pairs
  omega

omit g six all

def DispersedRemaining : Prop :=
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
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem dispersed_iff : ResidualGain ↔ DispersedRemaining := by
  rw [mass_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet a b c d e f _ _ _ r U q
    exact solve K data sphere internal count geom all cover meet a b c d e f r U q
  intro rest W _ _ K _ data sphere internal count geom all cover meet a b c d e f r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet a b c d e f ?_ ?_ ?_ r U state)
  · apply le_of_not_gt
    intro few
    apply no
    apply sparse_gain data sphere geom internal all state.narrow
    have bound : (sparseLarge (dual data sphere)).card ≤ (LargeFaces (dual data sphere)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · exact le_of_not_gt fun low => no (dispersed_gain data sphere geom internal all state.narrow low)
  exact fun hit => no (window_gain data sphere geom internal all state.narrow hit)

theorem onePair_of_dispersed (h : DispersedRemaining) : OnePair :=
  onePair_of_residual (dispersed_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
