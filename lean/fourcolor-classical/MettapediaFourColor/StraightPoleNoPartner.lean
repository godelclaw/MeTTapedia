import MettapediaFourColor.StraightPoleCapped
import MettapediaFourColor.LocalPortFloodDivide

/-!
# No shared neighbour for two bare pentagons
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


open Surround Port.Wheel ExceptionalOverlap ExceptionalCoreCollision
variable {r : V → F2} {U : Finset V} (six : CubicDualInternallySixConnected G)
include g six

/-- No assumption on the degrees around the other pentagon. -/
theorem no_pentagon_tip (fields : LowWheels H) (fail : ¬TaitColorable G) {p q x y : Face D}
    (bare : BareFive H p) (five : (H).degree q = 5) (ne : p ≠ q)
    (px : (H).Adj p x) (py : (H).Adj p y) (xy : (H).Adj x y)
    (xq : (H).Adj x q) (yq : (H).Adj y q) : False := by
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have cov := low_covered D sph g six fields fail
  have finish {u v} (h : Corner (Port.Height.Flood.turn D sph shared) p u v)
      (k : (H).Adj v q) (l : (H).Adj u q) : False := by
    obtain ⟨z,row,i,j⟩ := RimAt.start a bare.1 h
    apply fail
    apply capped_colour D sph shared g a fields bare.1 row
      (fun t => bare_hex a cov bare.1 bare.2 (row.spoke t)) five ne
    · rw [i]; exact k
    rw [j]; exact l
  rcases a.triangle_facial p x y px xy py.symm with h|h
  · exact finish h yq xq
  exact finish h xq yq

theorem no_partner (fields : LowWheels H) (fail : ¬TaitColorable G) {p q : Face D} :
    ¬Surround.Partner H p q := by
  rintro ⟨hp,hq,ne,x,px,qx⟩
  let shared := unique_edges D sph g six.1
  let a := geometry D sph shared g six
  have cov := low_covered D sph g six fields fail
  obtain ⟨v,xv,hv⟩ := sees cov hp.1 hp.2 px
  obtain ⟨y,_,py,xy,yq,_⟩ := paired_tips a cov hp px hq ne qx.symm xv hv.1
  exact no_pentagon_tip D sph g six fields fail hp hq.1 ne px py xy qx.symm yq

theorem single_partner_gain (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r U) {p q : Face D} (e : Surround.Partner H p q) :
    ∃ t, Better G r t := by
  apply gain_of_tait g state
  by_contra fail
  exact no_partner D sph g six (low_of_wheels (wheel_fields D sph g all)) fail e

end
end Sphere
end FourColor.Augment.Local.Straight
