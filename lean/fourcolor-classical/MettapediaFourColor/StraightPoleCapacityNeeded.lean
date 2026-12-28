import MettapediaFourColor.StraightPoleWindowsGain
import MettapediaFourColor.StraightPoleCapacity

/-!
# A degree budget independent of the total number of large vertices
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

open Port.Wheel Surround Port.Dual.Moment.Chamber
variable (six : CubicDualInternallySixConnected G)
include g six

theorem rimCapacity_needed (start : LowOpen H) (fields : LowWheels H) (arcs : LowArcs H) (fail : ¬TaitColorable G) :
    120 ≤ Surround.rimCapacity H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have guard := low_protected D sph g six arcs fail
  have cov := low_covered D sph g six fields fail
  have closed : NoOpen (Port.Height.Flood.turn D sph shared) :=
    no_open D sph shared g ok arcs fail
  have shut : ¬ HasWindow (Port.Height.Flood.turn D sph shared) :=
    fun win => fail (window_tait D sph shared g ok start win)
  have cost : (∑ v ∈ LargeFaces H, saved H v) + 120 ≤ 60 * (LargeFaces H).card :=
    save_budget ok cov (direction_balance D sph g six)
  have bill := Finset.sum_le_sum (s := LargeFaces H) fun x m =>
    save_quota ok cov guard closed shut (Finset.mem_filter.mp m).2
      (fun lone t => fail (lone_fits D sph shared g ok fields lone t))
  change (∑ i ∈ LargeFaces H, quota (largeDegree H i)) ≤ ∑ i ∈ LargeFaces H, saved H i at bill
  have account := quota_account H
  omega

theorem rimCapacity_tait (erase : EraseLow H) (low : Surround.rimCapacity H < 120) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  by_contra no
  exact low.not_ge (rimCapacity_needed D sph g six (low_open_of_erase st erase)
    (low_wheels st erase) (low_arcs st erase) no)

theorem sparse_needed (start : LowOpen H) (fields : LowWheels H) (arcs : LowArcs H)
    (fail : ¬TaitColorable G) : 6 ≤ (sparseLarge H).card ∧
      ((∀ i ∈ LargeFaces H, 2 ≤ largeDegree H i) → 8 ≤ (sparseLarge H).card) := by
  have h := rimCapacity_needed D sph g six start fields arcs fail
  constructor
  · have := rimCapacity_limit H
    omega
  intro pairs
  have := rimCapacity_of_pairs H pairs
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
