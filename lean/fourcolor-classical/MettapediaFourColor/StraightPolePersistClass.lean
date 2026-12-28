import MettapediaFourColor.StraightPolePersistGain

/-!
# Coherent triples throughout a permanently saturated class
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

open Chamber.Layer Chamber.Layer.Batch Port.Dual.Overlap

open Port.Dual.Persist
variable {x : Face D} {u v w : Face D → Ink} {n : ℕ} {f m : Ink}
variable {r : V → F2} {U : Finset V}

local notation "N" => SimpleGraph.neighborFinset (dual D sph) x

/-- Three actual openings supplied by one exterior at each stage.
Two successive rounds may be followed without changing the mark. -/
def Persistent : Prop :=
  ∀ x : Face D, (H).degree x = 5 → ∃ p, Vertex.Proper (Hole H x) p ∧
    ∀ q, Vertex.Route (Hole H x) p q → Saturated ((H).neighborFinset x) q ∧
      Coherent D sph x q ∧ ∀ t a b u,
        Round (Hole H x) q t a → Round (Hole H x) t u b →
          ∃ y ∈ choices ((H).neighborFinset x) q, (H).Adj x y ∧
            Defect H x y (put x q (q y)) ∧ Defect H x y (put x u (u y)) ∧
            Keeps H x q u y

include g in
theorem persist_or_gain (state : Narrow G r U)
    (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    (∃ t, Better G r t) ∨ Persistent D sph := by
  apply or_iff_not_imp_left.mpr
  intro no z five
  obtain ⟨p,hp,sat,_⟩ := (field_or_gain D sph g state five all).resolve_left no
  have stays {q} (h : Vertex.Route (Hole H z) p q) :
      Saturated ((H).neighborFinset z) q := by
    by_contra fail
    exact no (gain_vacancy D sph g state five hp sat h fail)
  refine ⟨p,hp,fun q h => ⟨stays h,common_field D sph five
    (Vertex.route_proper hp h) (stays h),?_⟩⟩
  intro t a b u first last
  have mid := h.trans first.route
  have w := Persist.Walk.next (.next (.start first.start (stays h)) first (stays mid))
    last (stays (mid.trans last.route))
  have card := (SimpleGraph.card_neighborFinset_eq_degree _ _).trans five
  obtain ⟨i,hi,hj,path⟩ := Persist.hold (neighbors D sph z) card w (by decide)
  exact ⟨i,hi,(neighbors D sph z _).mp (Finset.mem_filter.mp hi).1,
    Persist.mark (neighbors D sph z) first.start hi,
    Persist.mark (neighbors D sph z) last.last hj,path⟩

end
end Sphere
end FourColor.Augment.Local.Straight
