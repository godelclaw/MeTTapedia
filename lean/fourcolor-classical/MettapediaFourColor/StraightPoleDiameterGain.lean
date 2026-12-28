import MettapediaFourColor.StraightPoleTriangleVisits
import MettapediaFourColor.StraightPoleBatchGain

/-!
# A shared fourth-colour vertex in the native obstruction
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

def DiameterSupply {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} [J.LocallyFinite]
    (T : Data J) := BatchSupply T ∧ JunctionSupply T

variable (six : CubicDualInternallySixConnected G)
include g six

theorem diameter_supply (erase : EraseLow H) (fail : ¬TaitColorable G) :
    DiameterSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  refine ⟨batch_supply D sph g six erase fail,junction_supply ok (multi_disks D sph shared g ok)
    (low_open_of_erase (actual D sph shared g ok) erase) ?_⟩
  rintro ⟨q,proper⟩
  exact fail (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem junction_deficit (erase : EraseLow H) (fail : ¬TaitColorable G) :
    30 * LeafPay.missed H +
      11 * ((Fives H).filter (fun p => LeafPay.Clean H p ∧
          SupportsJunction (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) p)).card ≥
      30 * (12 + LeafPay.above H) := by
  have sup := diameter_supply D sph g six erase fail
  have need : ¬ LeafPay.shortage H := fun h => fail (leaf_tait D sph g six erase h)
  have size : LeafPay.triangles H ≤
      ((Fives H).filter (fun p => LeafPay.Clean H p ∧
          SupportsJunction (Port.Height.Flood.turn D sph
            (unique_edges D sph g six.1)) p)).card := by
    refine Finset.card_le_card ?_
    intro p hp
    obtain ⟨m,c,t⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨m,c,at_junction sup.2 (Finset.mem_filter.mp m).2 t⟩
  unfold LeafPay.shortage at need
  omega

variable (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include all
variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
include state

theorem diameter_gain
    (no : ¬ DiameterSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  exact no (diameter_supply D sph g six (erase_single D sph g all) fail)

theorem few_junctions_gain (contact : LowContact H)
    (few : ((Fives H).filter (SupportsJunction
      (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)))).card ≤ 32) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  have sup := diameter_supply D sph g six (erase_single D sph g all) fail
  have size : LeafPay.triangles H ≤ 32 := by
    refine le_trans (Finset.card_le_card ?_) few
    intro p hp
    obtain ⟨m,_,t⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨m,at_junction sup.2 (Finset.mem_filter.mp m).2 t⟩
  exact fail (leaf_tait D sph g six (erase_single D sph g all) (LeafPay.thirty_two contact size))

end
end Sphere
end FourColor.Augment.Local.Straight
