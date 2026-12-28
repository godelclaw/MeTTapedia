import MettapediaFourColor.StraightPoleContourSupply

/-!
# One conflict-free cut improves the original state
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

def ContourSupply {U : Type} [Fintype U] [DecidableEq U] {J : SimpleGraph U} [J.LocallyFinite]
    (T : Data J) := ObstructionSupply T ∧ LocalConflicts T

variable (six : CubicDualInternallySixConnected G)
include g six

theorem contour_supply (erase : EraseLow H) (fail : ¬TaitColorable G) :
    ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have supply := obstruction_supply D sph g six erase fail
  exact ⟨supply,local_conflicts D sph shared g ok supply.2⟩

variable {r : V → F2} {U : Finset V} (state : Narrow G r U)
include state

open Port.Dual.Moment.Chamber.Layer Port.Wheel.Parallel.Ternary.ThreeFives
open Diameter

/-- The selected rim is read from the rotation before choosing a field.
The original deficient signs are improved without calling minimality. -/
theorem interface_gain {d : (dual D sph).Dart}
    (h : TriangleAt (Port.Height.Flood.turn D sph (unique_edges D sph g six.1)) d) :
    let T := Port.Height.Flood.turn D sph (unique_edges D sph g six.1)
    let J := MultiArc.graph keep T d
    ∃ b, TriangleRim T d b ∧
      ∀ p, Vertex.Proper J p → p ∘ b = w0 →
        FreeBond J p b → ∃ q, Better G r q := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨b,rim,check⟩ := triangle_requests ok (multi_disks D sph shared g ok) h
    (triangle_integrates D sph shared g ok h)
  refine ⟨b,rim,fun p good home test => ?_⟩
  obtain ⟨_,_,u,_,proper,_⟩ := (check p good home).1 test
  exact gain_of_tait g state (Chamber.colour (D := D) (q := u) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem contour_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (no : ¬ ContourSupply (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) :
    ∃ q, Better G r q := by
  apply gain_of_tait g state
  by_contra fail
  exact no (contour_supply D sph g six (erase_single D sph g all) fail)

end
end Sphere
end FourColor.Augment.Local.Straight
