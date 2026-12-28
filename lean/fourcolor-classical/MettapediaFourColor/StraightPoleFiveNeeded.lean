import MettapediaFourColor.StraightPoleSaveRim
import MettapediaFourColor.StraightPoleEraseTait

/-!
# A failed repair with exterior fields requires five large vertices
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

theorem five_needed (fields : WheelFields H) (arcs : ArcFields H) (fail : ¬TaitColorable G) :
    5 ≤ (LargeFaces H).card := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have guard := protected_rims D sph g six arcs fail
  have cov := covered D sph g six fields fail
  have cost : (∑ v ∈ LargeFaces H, saved H v) + 120 ≤ 60 * (LargeFaces H).card :=
    save_budget ok cov (direction_balance D sph g six)
  have bill := Finset.sum_le_sum (s := LargeFaces H) fun x m =>
    save_rim ok cov guard (Finset.mem_filter.mp m).2
      (fun t => fail (fits_tait D sph shared g ok fields t))
  change (∑ _ ∈ LargeFaces H, 31) ≤ ∑ v ∈ LargeFaces H, saved H v at bill
  rw [Finset.sum_const,smul_eq_mul] at bill
  omega

theorem four_tait (erase : EraseLow H) (few : (LargeFaces H).card ≤ 4) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  have arcs : ArcFields H := fun _ _ e => arc_erased ok st erase few e
  by_contra no
  exact few.not_gt (five_needed D sph g six (wheels_erased ok st erase few) arcs no)

end
end Sphere
end FourColor.Augment.Local.Straight
