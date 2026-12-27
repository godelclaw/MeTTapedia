import MettapediaFourColor.StraightPoleQuarterGain
import MettapediaFourColor.StraightPoleDebtMap

/-!
# Charging only large vertices with no large neighbour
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

theorem debt_needed (fields : WheelFields H)
    (thin : Surround.Sparse H) (free : NoTriangle H) (fail : ¬TaitColorable G) :
    72 ≤ debtSix H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have cov := covered D sph g six fields fail
  refine six_total ok (direction_balance D sph g six) cov thin free ?_
    (fun _ s => fail (fits_tait D sph shared g ok fields s))
  rintro v high hot ⟨w,e,large⟩
  exact fail (touching_tait D sph shared g ok fields cov thin high (free v high) e large hot)

theorem debt_colour (clear : ¬CrowdedHigh H) (free : NoTriangle H)
    (small : debtSix H < 72) : TaitColorable G := by
  by_contra no
  exact small.not_ge (debt_needed D sph g six (fields_from_geometry D sph g six (.inl clear))
    (uncrowded_sparse D sph g six clear no) free no)

variable (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include size all

theorem debt_gain (state : Narrow G r U) (free : NoTriangle H)
    (small : debtSix H < 72) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra no
  exact small.not_ge (debt_needed D sph g six (wheel_fields D sph g all)
    (sparse D sph g six size all no) free no)

theorem seven_gain (state : Narrow G r U) (free : NoTriangle H)
    (avoid : ∀ v, (H).degree v ≤ 7 ∨ 36 ≤ (H).degree v) : ∃ q, Better G r q :=
  debt_gain D sph g six size all state free (by rw [debt_zero avoid]; decide)

omit g six size all

def DebtRemaining : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj]
    (data : Data K) (sphere : BridgelessSphericalCubicMapData data.toRotationSystem),
    CubicDualInternallySixConnected K → 20 ≤ Fintype.card W → Geometry K →
    (∀ i j, K.Adj i j → ∃ f, FourColor.Augment.Local.Single K i j f) →
    ClusterCover (dual data sphere) → Meeting (dual data sphere) →
    (NoTriangle (dual data sphere) → 12 ≤ crossLoad (dual data sphere)) →
    (NoTriangle (dual data sphere) → 48 ≤ quarters (dual data sphere)) →
    (NoTriangle (dual data sphere) → 72 ≤ debtSix (dual data sphere)) →
    ∀ r U, Residual K (FourColor.Augment.Local.around data) r U → ∃ q, Better K r q

theorem debt_iff : ResidualGain ↔ DebtRemaining := by
  rw [quarter_iff]
  constructor
  · intro solve W _ _ K _ data sphere internal count geom all cover meet cross bill _ r U state
    exact solve K data sphere internal count geom all cover meet cross bill r U state
  intro rest W _ _ K _ data sphere internal count geom all cover meet cross bill r U state
  by_contra no
  refine no (rest K data sphere internal count geom all cover meet cross bill ?_ r U state)
  intro free
  exact le_of_not_gt fun t => no (debt_gain data sphere geom internal count all state.narrow free t)

theorem onePair_of_debt (h : DebtRemaining) : OnePair :=
  onePair_of_residual (debt_iff.mpr h)

end
end Sphere
end FourColor.Augment.Local.Straight
