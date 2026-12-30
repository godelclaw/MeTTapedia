import MettapediaFourColor.StraightAngleGain
import MettapediaFourColor.StraightAnglePalette
import MettapediaFourColor.StraightEdgeTurn

/-!
# From a finite palette to the actual dual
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

open Pay Pay.Angle
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

/-- The palette is the only finite calculation outside this theorem.
It is independent of every input graph. -/
theorem twelve_tait (library : Endgame) (erase : EraseLow H)
    (few : (LargeFaces H).card ≤ 12) : TaitColorable G := by
  by_contra fail
  have dom := geometry D sph (unique_edges D sph g six.1) g six
  have safe := guards_of_erase D sph g six erase fail
  have blocked : ¬SoleTurn H := fun s => fail (sole_turn_tait D sph g six erase s)
  have wings := quiet_of_erase D sph g six erase fail
  have no := fun op => fail
    (contract_tait D sph (unique_edges D sph g six.1) g dom erase op)
  obtain ⟨a,b,c,⟨p⟩⟩ := library
  have t := tight dom safe blocked wings no few
  obtain ⟨f,w⟩ := Stage.two_rounds dom t safe blocked wings no a b c
  have sphere := tiled_sphere D sph g six
  have col := Angle.paint dom sphere p w
  obtain ⟨bits,ok⟩ := (EdgeTurn.criterion B sphere).mpr col
  exact fail (bit_tait D sph g six ok)

variable {s : V → F2} {U : Finset V}

theorem twelve_gain (library : Endgame) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G s U) (few : (LargeFaces H).card ≤ 12) :
    ∃ q, Better G s q :=
  gain_of_tait g state (twelve_tait D sph g six library (erase_single D sph g all) few)

end
end Sphere
end FourColor.Augment.Local.Straight
