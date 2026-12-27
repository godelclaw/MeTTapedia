import MettapediaFourColor.LocalPortFloodPentagonPivot

/-!
# When a large face neighbours both a five and a six
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)


variable (fields : WheelFields (dual D sph))


theorem step_round {W : Type} {H : SimpleGraph W} [H.LocallyFinite] [Finite W]
    {R : Data H} (geo : WheelGeometricDomain.Data R) {p v y : W}
    (five : H.degree p = 5) (link : H.Adj p v) (side : H.Adj p y) (along : H.Adj v y) :
    ∃ x, H.Adj p x ∧ v ∉ Wheel.core H x ∧
      ∀ i, H.Adj p i → H.Adj x i → i = y ∨ v ∉ Wheel.core H i := by
  let d : H.Dart := ⟨(p,v),link⟩
  let z (i : Index 0) := petal R d i
  have edge (i j) : H.Adj (z i) (z j) ↔ Near i j :=
    (petal_edge_iff R d geo.cyclic (n := 0) five geo.triangular
      geo.triangle_facial i j).trans (or_congr eq_comm eq_comm)
  have miss (i : Index 0) (f : i = 2 ∨ i = 3) : v ∉ Wheel.core H (z i) := by
    have test : ∀ i : Index 0, (i = 2 ∨ i = 3) → 0 ≠ i ∧ ¬Near i 0 := by
      unfold Near
      decide
    rintro (eq|e)
    · exact (test i f).1 (petal_injective R d geo.cyclic (n := 0) five eq)
    exact (test i f).2 ((edge i 0).mp e)
  obtain ⟨j,h⟩ : ∃ j, z j = y := WheelNeighborhood.covers R d geo.cyclic (n := 5) five side
  have adj : Near 0 j := (edge 0 j).mp (by rwa [h])
  have test : ∀ j : Index 0, Near 0 j → ∃ k : Index 0, (k = 2 ∨ k = 3) ∧
      ∀ i, Near k i → i = j ∨ i = 2 ∨ i = 3 := by
    unfold Near
    decide
  obtain ⟨k,dist,ok⟩ := test j adj
  refine ⟨z k,petal_adjacent R d _,miss k dist,?_⟩
  intro i e l
  obtain ⟨a,rfl⟩ : ∃ a, z a = i := WheelNeighborhood.covers R d geo.cyclic (n := 5) five e
  rcases ok a ((edge _ _).mp l) with rfl|b
  · exact .inl h
  exact .inr (miss a b)

include g six fields in
theorem touching_transition {p v y : Face D} (five : (dual D sph).degree p = 5)
    (link : (dual D sph).Adj p v) (side : (dual D sph).Adj p y)
    (along : (dual D sph).Adj v y) (wide : (dual D sph).degree y ≠ 5)
    (ball : ExceptBall (dual D sph) v 4 p) : TaitColorable G := by
  let geo := geometry D sph (unique_edges D sph g six.1) g six
  by_contra no
  have notFive (x) (near : (dual D sph).Adj p x) (far : v ∉ Wheel.core (dual D sph) x) :
      (dual D sph).degree x ≠ 5 :=
    fun h => no (pentagon_pivot D sph g six fields five link near far (ball.step near) h)
  obtain ⟨x,near,far,flanks⟩ := step_round geo five link side along
  apply no
  refine pivot_colour D sph g six fields five link near far (ball.step near)
    (notFive x near far) ?_
  intro i e j
  rcases flanks i e j with rfl|h
  · exact wide
  exact notFive i e h

end Flood

end
end FourColor.Augment.Local.Port.Height
