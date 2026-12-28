import MettapediaFourColor.StraightPoleWindowsField
import MettapediaFourColor.LocalPortFloodMultiArc
import MettapediaFourColor.StraightPoleSixGain

/-!
# Two supplies for the same joint exterior repair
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

include g geo in
theorem multi_disks : MultiDisks geo := by
  intro n s k nz nk keep O L a d degree prof
  exact multi_divides D sph uniq g geo a d degree prof

include g in
theorem low_open_single (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : LowOpen H := by
  intro v x vx _
  obtain ⟨p,_,good⟩ := open_edge D sph g vx all
  refine ⟨p,?_⟩
  intro i j e iv jv _ _ eq
  rcases good e eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact iv rfl
  exact jv rfl

include g geo in
theorem window_tait (start : LowOpen H) (hit : HasWindow R) : TaitColorable G := by
  obtain ⟨q,proper⟩ := window_field geo (multi_disks D sph uniq g geo) start hit
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

variable (six : CubicDualInternallySixConnected G)
include g six in
theorem window_of_erase (erase : EraseLow H)
    (hit : HasWindow (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact window_tait D sph shared g ok (low_open_of_erase (actual D sph shared g ok) erase) hit

include g six in
theorem window_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (hit : HasWindow (Port.Height.Flood.turn D sph (unique_edges D sph g six.1))) :
    ∃ q, Better G r q := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  exact gain_of_tait g state (window_tait D sph shared g ok (low_open_single D sph g all) hit)

end
end Sphere
end FourColor.Augment.Local.Straight
