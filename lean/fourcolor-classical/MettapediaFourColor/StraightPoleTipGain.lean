import MettapediaFourColor.StraightPoleTipSupply
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleGuards

/-!
# A shared tip suffices at any of the shorter perimeters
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

include g in
theorem short_move_tait (fields : LowWheels H) (win : ShortMove geo) : TaitColorable G := by
  obtain ⟨d,hub,small,k,inst,L,ord,profile,i,five,via⟩ := win
  obtain ⟨p,hp⟩ := fields d.adj small
  have edge := L.seam_eq geo d hub profile ord i
  obtain ⟨q,hq,u,keep⟩ := L.short_colour geo d hub profile ord i (by rw [edge]; exact five)
    via (divides D sph uniq g geo L d hub profile ord) hp
  let f := fun v => PhysicalKempeBoundary.palette (u v)
  have proper : Vertex.Proper H f :=
    fun _ _ e eq => u.valid e (PhysicalKempeBoundary.palette.injective eq)
  exact Chamber.colour (D := D) (q := f) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

variable (six : CubicDualInternallySixConnected G)
include g six

theorem shared_tip_tait (erase : EraseLow H) (tip : SharedTip H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  exact short_move_tait D sph shared g ok (low_wheels st erase) (shared_supplies ok tip)

variable {r : V → F2} {U : Finset V}
theorem shared_tip_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (tip : SharedTip H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (shared_tip_tait D sph g six (erase_single D sph g all) tip)

end
end Sphere
end FourColor.Augment.Local.Straight
