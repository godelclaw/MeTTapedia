import MettapediaFourColor.StraightPolePartner
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Shared neighbours form a matching on the remaining bare pentagons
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
variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
  (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
include g six all

theorem partner_unique (fail : ¬TaitColorable G) {p q s : Face D}
    (e : Surround.Partner H p q) (f : Surround.Partner H p s) : q = s := by
  by_contra diff
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have cov := low_covered D sph g six (low_of_wheels (wheel_fields D sph g all)) fail
  obtain ⟨x,px,_⟩ := e.2.2.2
  obtain ⟨v,row,_⟩ := RimAt.around a e.1.1 px
  obtain ⟨i,j,rfl,⟨t,dt,nt,b,c⟩,w,dw,nw,d,u⟩ := partner_places a cov e f diff row
  have hex (k) := bare_hex a cov e.1.1 e.1.2 ((row.add i).spoke k)
  apply fail
  apply tandem_colour D sph shared g a e.1.1 (row.add i) (hex 0) (hex 1) (hex 2) (hex 3)
    dt.1 nt _ _ dw.1 nw _ _ all
  · simpa only [zero_add] using b
  · simpa only [add_comm 1 i] using c
  · simpa only [add_comm 2 i] using d
  · rw [show (3 : Fin 5) = 2+1 from rfl, add_comm _ i, ← add_assoc]
    exact u

theorem partner_gain (state : Narrow G r U) {p q s : Face D}
    (e : Surround.Partner H p q) (f : Surround.Partner H p s) (ne : q ≠ s) : ∃ t, Better G r t := by
  apply gain_of_tait g state
  by_contra fail
  exact ne (partner_unique D sph g six all fail e f)

end
end Sphere
end FourColor.Augment.Local.Straight
