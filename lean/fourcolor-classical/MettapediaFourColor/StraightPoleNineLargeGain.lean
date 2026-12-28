import MettapediaFourColor.StraightPoleTenLarge
import MettapediaFourColor.StraightPoleErasedTip

/-!
# Up to nine large dual vertices using ordinary erasure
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

theorem quiet_of_erase (erase : EraseLow H) (fail : ¬TaitColorable G) :
    QuietWings H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have none : ¬ ∃ p, Vertex.Proper H p := by
    rintro ⟨p,hp⟩
    exact fail (Chamber.colour (D := D) (q := p) sph g
      (fun l => hp (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))
  refine ⟨fun hit => none (same_erased ok (arc_disks D sph shared g ok) erase hit),
    fun hit => fail (wings_of_erase D sph g six erase hit),?_⟩
  intro a b hit
  have ne : (H).degree b ≠ 6 :=
    fun db => none (six_erased ok (multi_disks D sph shared g ok) erase hit db)
  have base : 5 ≤ (H).degree b := ok.minimum_degree b
  have := hit.2.1
  omega

theorem lower_ten (erase : EraseLow H) (fail : ¬TaitColorable G) :
    10 ≤ (LargeFaces H).card :=
  Balance.ten_large (geometry D sph (unique_edges D sph g six.1) g six)
    (guards_of_erase D sph g six erase fail)
    (fun t => fail (sole_turn_tait D sph g six erase t)) (quiet_of_erase D sph g six erase fail)

theorem nine_large_tait (erase : EraseLow H) (few : (LargeFaces H).card ≤ 9) :
    TaitColorable G := by
  by_contra fail
  have := lower_ten D sph g six erase fail
  omega

variable {r : V → F2} {U : Finset V}
theorem nine_large_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (few : (LargeFaces H).card ≤ 9) :
    ∃ q, Better G r q :=
  gain_of_tait g state (nine_large_tait D sph g six (erase_single D sph g all) few)

end
end Sphere
end FourColor.Augment.Local.Straight
