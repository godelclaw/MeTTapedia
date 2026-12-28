import MettapediaFourColor.StraightPoleThirtySeven
import MettapediaFourColor.StraightPoleFiveGain

/-!
# Six large vertices are necessary, with only low-petal exterior supply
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

omit six in
include geo in
theorem no_open (arcs : LowArcs H) (fail : ¬TaitColorable G) : NoOpen R := by
  intro n e deg low test
  obtain ⟨q,proper⟩ := arc_field_route geo arcs (arc_disks D sph uniq g geo) e deg low test
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem six_needed (fields : LowWheels H) (arcs : LowArcs H) (fail : ¬TaitColorable G) :
    6 ≤ (LargeFaces H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have guard := low_protected D sph g six arcs fail
  have cov := low_covered D sph g six fields fail
  have closed : NoOpen (Port.Height.Flood.turn D sph shared) :=
    no_open D sph shared g ok arcs fail
  have cost : (∑ v ∈ LargeFaces H, saved H v) + 120 ≤ 60 * (LargeFaces H).card :=
    save_budget ok cov (direction_balance D sph g six)
  have bill := Finset.sum_le_sum (s := LargeFaces H) fun x m =>
    save_thirty_seven ok cov guard closed (Finset.mem_filter.mp m).2
      (fun lone t => fail (lone_fits D sph shared g ok fields lone t))
  change (∑ _ ∈ LargeFaces H, 37) ≤ ∑ v ∈ LargeFaces H, saved H v at bill
  rw [Finset.sum_const,smul_eq_mul] at bill
  omega

theorem five_tait (erase : EraseLow H) (few : (LargeFaces H).card ≤ 5) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  by_contra no
  exact few.not_gt (six_needed D sph g six (low_wheels st erase) (low_arcs st erase) no)

end
end Sphere
end FourColor.Augment.Local.Straight
