import MettapediaFourColor.StraightPoleStaggerMove
import MettapediaFourColor.StraightPoleEquality
import MettapediaFourColor.StraightPoleTipGain
import MettapediaFourColor.StraightPoleSoleGain
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleGuards

/-!
# Eight arbitrary large vertices in the native graph and the residual step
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

theorem eight_large_tait (erase : EraseLow H) (few : (LargeFaces H).card ≤ 8) :
    TaitColorable G := by
  by_contra fail
  have h := guards_of_erase D sph g six erase fail
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have noTurn : ¬SoleTurn H := fun t => fail (sole_turn_tait D sph g six erase t)
  have every := fun a high => all_staggered ok h noTurn few (a := a) high
  have pos := eight_or_more ok h
  obtain ⟨a,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) pos)
  have high : 7 ≤ (H).degree a := (Finset.mem_filter.mp m).2
  have win := stagger_move ok every high
  exact fail (short_move_tait D sph shared g ok (low_wheels (actual D sph shared g ok) erase) win)

variable {r : V → F2} {U : Finset V}
theorem eight_large_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (few : (LargeFaces H).card ≤ 8) :
    ∃ q, Better G r q :=
  gain_of_tait g state (eight_large_tait D sph g six (erase_single D sph g all) few)

end
end Sphere
end FourColor.Augment.Local.Straight
