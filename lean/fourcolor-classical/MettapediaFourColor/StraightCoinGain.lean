import MettapediaFourColor.StraightCoinCapacity

/-!
# Gain from the surviving capacity of the dual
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


open Surround Port.Wheel Surround.EndCount

variable (six : CubicDualInternallySixConnected G)
include g six

open Pay

/-- A failed erasure induction needs this much capacity in the actual
large-vertex graph of the dual. No assumption on a choice of contacts. -/
theorem capacity_required (erase : EraseLow H) (fail : ¬TaitColorable G) :
    432 ≤ Pay.capacity H (LargeFaces H) := by
  rw [Pay.total]
  exact Pay.demand (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail)
    (fun t => fail (sole_turn_tait D sph g six erase t)) (quiet_of_erase D sph g six erase fail)

theorem low_capacity_tait (erase : EraseLow H) (small : Pay.capacity H (LargeFaces H) < 432) :
    TaitColorable G := by
  by_contra fail
  exact small.not_ge (capacity_required D sph g six erase fail)

theorem ten_large_tait (erase : EraseLow H) (few : (LargeFaces H).card ≤ 10) :
    TaitColorable G :=
  low_capacity_tait D sph g six erase (ten few _ (Finset.Subset.refl _))

variable {r : V → F2} {U : Finset V}

theorem capacity_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (small : Pay.capacity H (LargeFaces H) < 432) :
    ∃ q, Better G r q :=
  gain_of_tait g state (low_capacity_tait D sph g six (erase_single D sph g all) small)

theorem ten_large_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (few : (LargeFaces H).card ≤ 10) :
    ∃ q, Better G r q :=
  capacity_gain D sph g six all state (ten few _ (Finset.Subset.refl _))

end
end Sphere
end FourColor.Augment.Local.Straight
