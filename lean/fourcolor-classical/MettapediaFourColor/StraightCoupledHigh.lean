import MettapediaFourColor.StraightCoupledWheel
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Every coupled pentagon must touch a large face if progress fails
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


open Port.Wheel Diamond
variable {x : Face D} {r : V → F2} {U : Finset V}
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  (six : CubicDualInternallySixConnected G)
include g six

/-- A single field on the actual puncture suffices. -/
theorem coupled_tait (c : Coupled H x)
    (low : ∀ y, (H).Adj x y → (H).degree y ≤ 6)
    (fields : WheelFields H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨y,e,_⟩ := c.2
  obtain ⟨p,h⟩ := fields ⟨(x,y),e⟩
  have good : Vertex.Proper (Wheel.puncture H x) p :=
    fun _ _ a => h a.2.2 a.1 a.2.1
  obtain ⟨q,_,proper⟩ := coupled_route D sph shared g ok c low good
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

include all

theorem coupled_gain (state : Narrow G r U) (c : Coupled H x)
    (low : ∀ y, (H).Adj x y → (H).degree y ≤ 6) : ∃ q, Better G r q :=
  gain_of_tait g state (coupled_tait D sph g six c low (wheel_fields D sph g all))

theorem coupled_high (state : Narrow G r U) (no : ¬∃ q, Better G r q)
    (c : Coupled H x) : ∃ y, (H).Adj x y ∧ 7 ≤ (H).degree y := by
  by_contra! h
  exact no (coupled_gain D sph g all six state c fun y e => Nat.le_of_lt_succ (h y e))

/-- The immediate-neighbour condition holds throughout the patch,
including its terminal site. -/
theorem guarded_residual (initial : Residual G (FourColor.Augment.Local.around D) r U)
    (no : ¬∃ q, Better G r q) :
    ClusterCover H ∧ ∀ x, Coupled H x →
      (∃ h, (H).Adj x h ∧ 7 ≤ (H).degree h) ∧
      ∃ z, Coupled H z ∧ Reach H (Low H) x z ∧
        Diamond.Sheltered (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) z := by
  obtain ⟨b,t⟩ := patch_obstruction D sph g all six initial no
  exact ⟨b,fun y c => ⟨coupled_high D sph g all six initial.narrow no c,t y c⟩⟩

end
end Sphere
end FourColor.Augment.Local.Straight
