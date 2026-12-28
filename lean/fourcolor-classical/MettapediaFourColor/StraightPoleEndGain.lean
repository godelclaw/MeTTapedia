import MettapediaFourColor.StraightPoleEndConditions

/-!
# Large face and component counts as native improvement tests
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
variable (six : CubicDualInternallySixConnected G)
include g six

open Surround.EndCount

theorem counts_of_failure (erase : EraseLow H) (fail : ¬TaitColorable G) :
    Required H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  apply EndCount.necessary ok (guards_of_erase D sph g six erase fail) _
    (no_double_move D sph g six erase fail)
  intro win
  exact fail (small_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)

theorem few_large_tait (erase : EraseLow H) (contact : LowContact H)
    (few : (LargeFaces H).card ≤ 19) : TaitColorable G := by
  by_contra fail
  have := (isolated_groups (counts_of_failure D sph g six erase fail) contact).1
  omega

theorem few_components_tait (erase : EraseLow H) (contact : LowContact H)
    (few : ∀ I ⊆ active H, Divided H I → I.card ≤ 7) : TaitColorable G := by
  by_contra fail
  obtain ⟨I,sub,_,spaced,size⟩ :=
    (isolated_groups (counts_of_failure D sph g six erase fail) contact).2
  have := few I sub spaced
  omega

variable {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (state : Narrow G r U)
include all state

theorem end_counts_gain (bad : ¬Required H) : ∃ q, Better G r q := by
  apply gain_of_tait g state
  exact of_not_not fun fail => bad (counts_of_failure D sph g six (erase_single D sph g all) fail)

end
end Sphere
end FourColor.Augment.Local.Straight
