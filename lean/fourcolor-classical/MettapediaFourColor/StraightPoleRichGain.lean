import MettapediaFourColor.StraightPoleRichSupply
import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.StraightPoleGuards

/-!
# Closing a pair of adjacent sevens using the restored exterior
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
theorem movable_tait (fields : LowWheels H) (win : Movable geo) : TaitColorable G := by
  obtain ⟨d,hub,small,L,num,profile,i,five,via⟩ := win
  obtain ⟨p,hp⟩ := fields d.adj small
  have ord := Row.ordered num.fits
  rw [num.eq] at ord
  have edge := L.seam_eq geo d hub profile ord i
  obtain ⟨q,hq,u,keep⟩ := L.via_colour geo d hub profile ord i (by rw [edge]; exact five)
    via (divides D sph uniq g geo L d hub profile ord) hp
  let f := fun v => PhysicalKempeBoundary.palette (u v)
  have proper : Vertex.Proper H f :=
    fun _ _ e eq => u.valid e (PhysicalKempeBoundary.palette.injective eq)
  exact Chamber.colour (D := D) (q := f) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

variable (six : CubicDualInternallySixConnected G)
include g six

theorem rich_tait (erase : EraseLow H) (rich : RichPair H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  have st := actual D sph shared g ok
  rcases rich_supplies ok rich with window|moved
  · exact window_tait D sph shared g ok (low_open_of_erase st erase) window
  exact movable_tait D sph shared g ok (low_wheels st erase) moved

variable {r : V → F2} {U : Finset V}
theorem rich_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) (rich : RichPair H) :
    ∃ q, Better G r q :=
  gain_of_tait g state (rich_tait D sph g six (erase_single D sph g all) rich)

end
end Sphere
end FourColor.Augment.Local.Straight
