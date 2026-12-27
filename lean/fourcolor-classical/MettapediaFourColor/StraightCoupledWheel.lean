import MettapediaFourColor.StraightDiamondChoice
import MettapediaFourColor.LocalPortParallelFit
import MettapediaFourColor.LocalPortFloodDivide

/-!
# An exterior route on any wheel below a winning profile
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

variable {x : Face D} {p : Face D → Ink}
include g geo

/-- Only the upper bounds come from the strategy. All incidences, the
cyclic rim and its separating cuts come from the actual sphere. -/
theorem wheel_route {n k : ℕ} [NeZero k] {L : Layout n k}
    (numbered : Row.Numbered L) (win : Row.Repair L)
    (d : (H).Dart) (hub : (H).degree d.fst = n + 5)
    (low : ∀ i : Index n, (H).degree (petal R d (-i)) ≤ L.width i + 4)
    (ok : Vertex.Proper (Wheel.puncture H d.fst) p) :
    ∃ q, Vertex.Route (Wheel.puncture H d.fst) p q ∧ Vertex.Proper H q := by
  obtain ⟨r,z,E,prof,ord,repair⟩ := Parallel.select geo d numbered win low
  obtain ⟨q,path,h⟩ := repair _ (E.proper geo d hub prof ord ok)
    (divides D sph uniq g geo E d hub prof ord) p ok rfl
  obtain ⟨u,keep⟩ := E.restore geo d hub prof ord (Vertex.route_proper ok path) h
  let f := fun v => PhysicalKempeBoundary.palette (u v)
  have last : Vertex.Route (Wheel.puncture H d.fst) q f := Parallel.finish keep
  exact ⟨_,path.trans last,fun _ _ e eq => u.valid e (PhysicalKempeBoundary.palette.injective eq)⟩

/-- The immediate neighbours suffice. There is no degree restriction
on the surviving vertices, even on the first boundary. -/
theorem coupled_route (c : Diamond.Coupled H x)
    (low : ∀ y, (H).Adj x y → (H).degree y ≤ 6)
    (ok : Vertex.Proper (Wheel.puncture H x) p) :
    ∃ q, Vertex.Route (Wheel.puncture H x) p q ∧ Vertex.Proper H q := by
  obtain ⟨hub,y,xy,dy⟩ := c
  let d : (H).Dart := ⟨(x,y),xy⟩
  refine wheel_route D sph uniq g geo Rim56666.numbered Parallel.wheel d hub ?_ ok
  intro i
  by_cases e : i = 0
  · subst i
    rw [neg_zero]
    exact dy.le
  have two : Rim56666.shell.width i = 2 := by fin_cases i <;> first | contradiction | rfl
  rw [two]
  exact low _ (petal_adjacent R d (-i))

end
end Sphere
end FourColor.Augment.Local.Straight
