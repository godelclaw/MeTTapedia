import MettapediaFourColor.StraightCoupledHigh
import MettapediaFourColor.LocalPortParallelTen
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Every low face touching a pentagon gives an exterior repair or sees a large face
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


open Port.Wheel ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
variable {x y : Face D} {p : Face D → Ink}

include g geo in
/-- Keep the marked pentagonal petal first. All further degrees are
only bounded above. -/
theorem hex_route (xy : (H).Adj x y) (dx : (H).degree x = 6) (dy : (H).degree y = 5)
    (low : ∀ z, (H).Adj x z → (H).degree z ≤ 6)
    (ok : Vertex.Proper (Wheel.puncture H x) p) :
    ∃ q, Vertex.Route (Wheel.puncture H x) p q ∧ Vertex.Proper H q := by
  let d : (H).Dart := ⟨(x,y),xy⟩
  refine wheel_route D sph uniq g geo Parallel.numbered Parallel.Fixed.hex_repair d dx ?_ ok
  intro i
  by_cases e : i = 0
  · subst i
    rw [neg_zero]
    exact dy.le
  have two : Parallel.hex.width i = 2 := by fin_cases i <;> first | contradiction | rfl
  rw [two]
  exact low _ (petal_adjacent R d (-i))

include g geo in
theorem near_route (xy : (H).Adj x y) (dx : (H).degree x ≤ 6) (dy : (H).degree y = 5)
    (low : ∀ z, (H).Adj x z → (H).degree z ≤ 6)
    (ok : Vertex.Proper (Wheel.puncture H x) p) :
    ∃ q, Vertex.Route (Wheel.puncture H x) p q ∧ Vertex.Proper H q := by
  have ge := geo.minimum_degree x
  rcases dx.eq_or_lt with h|h
  · exact hex_route D sph uniq g geo xy h dy low ok
  exact coupled_route D sph uniq g geo ⟨le_antisymm (Nat.le_of_lt_succ h) ge,y,xy,dy⟩ low ok

variable (six : CubicDualInternallySixConnected G)
include g six

theorem near_tait (xy : (H).Adj x y) (dx : (H).degree x ≤ 6) (dy : (H).degree y = 5)
    (low : ∀ z, (H).Adj x z → (H).degree z ≤ 6)
    (fields : WheelFields H) : TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨p,h⟩ := fields ⟨(x,y),xy⟩
  have good : Vertex.Proper (Wheel.puncture H x) p :=
    fun _ _ a => h a.2.2 a.1 a.2.1
  obtain ⟨q,_,proper⟩ := near_route D sph shared g ok xy dx dy low good
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

end
end Sphere
end FourColor.Augment.Local.Straight
