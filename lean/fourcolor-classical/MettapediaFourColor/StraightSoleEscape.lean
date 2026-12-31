import MettapediaFourColor.StraightSoleEuler
import MettapediaFourColor.StraightIsolatedEscape
import MettapediaFourColor.StraightAngleGain

/-!
# A shared seven with two private pentagons gives a complete colouring

The input can come from the residual matching argument or from field
supply in an uncrowded core. The two orientations use the same repair.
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


open Surround Surround.Incidence EvenWheelBoundaryReading
open Port.Wheel.Parallel Port.Wheel Surround.Pay

include g geo in
theorem free_excluded (clear : ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    Plate.ClosedFree R ∧ Plate.ClosedFree (Plate.reflect R) := by
  have read : Moment.ReadsGraph D H := fun _ _ => Iff.rfl
  have surf := actual D sph uniq g geo
  constructor
  · intro P law z chart
    obtain ⟨c⟩ := law.cell
    obtain ⟨_,cover,repair⟩ := law.all
    obtain ⟨_,f⟩ := chart_field geo surf clear chart law.small.room law.inside c
    have disk := plate_divides D sph uniq g geo chart law.small.room law.small.joined
    obtain ⟨_,_,proper⟩ := chart.route geo law.small.room disk f (Plate.possible _ _ cover)
      (repair _ (fun i => f (chart.sides geo law.small.room i)))
    exact fail (read.colour sph g proper)
  · intro P law z chart
    obtain ⟨c⟩ := law.cell
    obtain ⟨_,cover,repair⟩ := law.all
    have back := chart.backwards law.small.mirrored
    obtain ⟨_,f⟩ := chart_field geo surf clear back law.small.reverse law.backInside c
    rw [Plate.back_graph] at f
    have disk := plate_divides D sph uniq g geo back law.small.reverse law.small.backward
    have rev := Plate.reflect_geo geo
    obtain ⟨_,_,proper⟩ := chart.route rev law.small.room (Plate.back_disk disk) f
      (Plate.possible _ _ cover) (repair _ (fun i => f (chart.sides rev law.small.room i)))
    exact fail (read.colour sph g proper)

variable (six : CubicDualInternallySixConnected G)
include g six

theorem private_spacing (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    Singles.Unique H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply Singles.unique_seven ok (pair_checks D sph g six start fail)
  · rcases start with erase|clear
    · exact (guards_of_erase D sph g six erase fail).closed
    have st := actual D sph shared g ok
    have arcs : LowArcs H := fun _ _ _ e _ _ _ => arc_field ok st clear e
    exact fun {_} => no_open D sph shared g ok arcs fail
  · intro t
    rcases start with erase|clear
    · exact fail (sole_turn_tait D sph g six erase t)
    have fields := low_of_wheels (fields_from_geometry D sph g six (.inl clear))
    exact fail (small_move_tait D sph shared g ok fields (sole_supplies ok t))
  · rcases start with erase|clear
    · exact Plate.closedFree_of_no (fun op => fail (contract_tait D sph shared g ok erase op))
    exact free_excluded D sph shared g ok clear fail

theorem private_balance (start : EraseLow H ∨ ¬CrowdedHigh H) (fail : ¬TaitColorable G) :
    (Singles.remainder H).card = 12 + Singles.total H :=
  Singles.remainder_eq (private_spacing D sph g six start fail) (direction_balance D sph g six)

theorem private_tait (start : EraseLow H ∨ ¬CrowdedHigh H) (pair : ¬Singles.Unique H) :
    TaitColorable G := by
  by_contra fail
  exact pair (private_spacing D sph g six start fail)

theorem private_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U) (pair : ¬Singles.Unique H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (private_tait D sph g six (.inl (erase_single D sph g all)) pair)

end
end Sphere
end FourColor.Augment.Local.Straight
