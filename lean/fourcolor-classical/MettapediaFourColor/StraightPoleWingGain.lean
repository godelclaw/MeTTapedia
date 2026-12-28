import MettapediaFourColor.StraightPoleWingBudget
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Requests and pentagon votes in an arbitrary spherical residual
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
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six all

theorem wing_bills (fail : ¬TaitColorable G) :
    QuietWings H ∧ WingBudget H := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have erase := erase_single D sph g all
  have quiet : QuietWings H := by
    refine ⟨fun hit => fail (same_wings_tait D sph shared g ok all hit),
      fun hit => fail (wings_of_erase D sph g six erase hit),?_⟩
    intro a b hit
    have ne : (H).degree b ≠ 6 :=
      fun db => fail (pushed_six_tait D sph shared g ok all hit db)
    have base : 5 ≤ (H).degree b := ok.minimum_degree b
    have := hit.2.1
    omega
  exact ⟨quiet,wing_budget ok quiet (counts_of_failure D sph g six erase fail)⟩

theorem wing_tait (contact : LowContact H)
    (few : (LargeFaces H).card ≤ 25 ∨ ∀ I ⊆ active H, Divided H I → I.card ≤ 9) :
    TaitColorable G := by
  by_contra fail
  have req := counts_of_failure D sph g six (erase_single D sph g all) fail
  obtain ⟨bound,I,sub,_,spaced,size⟩ :=
    wing_groups req (wing_bills D sph g six all fail).2 contact
  rcases few with small|groups
  · omega
  have := groups I sub spaced
  omega

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
include state

theorem wing_budget_gain (bad : ¬WingBudget H) : ∃ q, Better G r q :=
  gain_of_tait g state (of_not_not fun fail => bad (wing_bills D sph g six all fail).2)

theorem wing_groups_gain (contact : LowContact H)
    (few : (LargeFaces H).card ≤ 25 ∨ ∀ I ⊆ active H, Divided H I → I.card ≤ 9) :
    ∃ q, Better G r q :=
  gain_of_tait g state (wing_tait D sph g six all contact few)

end
end Sphere
end FourColor.Augment.Local.Straight
