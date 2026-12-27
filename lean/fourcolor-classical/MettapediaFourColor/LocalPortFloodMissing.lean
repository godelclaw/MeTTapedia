import MettapediaFourColor.LocalPortFloodChord

/-!
# An induced pentagon misses at least one incident face at each vertex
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
  (five : CyclicallyFiveEdgeConnected G)

private theorem step_edge : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide +kernel

private theorem no_triangle : ∀ i j k : Fin 5,
    (cycleGraph 5).Adj i j → (cycleGraph 5).Adj j k →
      (cycleGraph 5).Adj k i → False := by decide +kernel

variable (C : cycleGraph 5 ↪g dual D sph)

def faces : Finset (OrbitFace D.toRotationSystem) := Finset.univ.image C

theorem face_mem (i : Fin 5) : C i ∈ faces D sph C :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def crossing (i : Fin 5) : G.edgeSet :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique (orbitFaceBoundary D.toRotationSystem)
    Finset.univ uniq
    ((ActualDualRotation.dual_adj_iff _ _).mp (C.map_adj_iff.mpr (step_edge i)))

theorem crossing_left (i : Fin 5) : crossing D sph uniq C i ∈
    orbitFaceBoundary D.toRotationSystem (C i) :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_left _ _ _ _

theorem crossing_right (i : Fin 5) : crossing D sph uniq C i ∈
    orbitFaceBoundary D.toRotationSystem (C (i + 1)) :=
  sharedInteriorEdgeOfAdjOfPairwiseUnique_mem_faceBoundary_right _ _ _ _

include uniq in
/-- At every actual primal vertex, at least one of its three cyclic face
readings is absent from the induced five-cycle. -/
theorem missing_at_vertex (d : G.Dart) :
    ∃ f ∈ ({dartOrbitFace D.toRotationSystem d,
      dartOrbitFace D.toRotationSystem (D.toRotationSystem.rho d),
      dartOrbitFace D.toRotationSystem
        (D.toRotationSystem.rho (D.toRotationSystem.rho d))} :
          Finset (OrbitFace D.toRotationSystem)), f ∉ faces D sph C := by
  classical
  let RS := D.toRotationSystem
  let a := dartOrbitFace RS d
  let b := dartOrbitFace RS (RS.rho d)
  let c := dartOrbitFace RS (RS.rho (RS.rho d))
  have corner := ActualDualRotation.corner_at_vertex RS
    (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)
    uniq sph.spherical.cubic
    sph.vertexRotationCyclic d
  have ab : (dual D sph).Adj a b := corner.2.1
  have bc : (dual D sph).Adj b c :=
    (ExceptionalCoreOrientation.Corner.rotate (turn D sph uniq)
      (triangle_faces D sph uniq) corner).1.symm
  have ca : (dual D sph).Adj c a := corner.1.symm
  by_contra! all
  have ha := all a (by simp [a, RS])
  have hb := all b (by simp [b, RS])
  have hc := all c (by simp [c, RS])
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
  apply no_triangle i j k
  · exact C.map_adj_iff.mp (by simpa only [hi, hj] using ab)
  · exact C.map_adj_iff.mp (by simpa only [hj, hk] using bc)
  · exact C.map_adj_iff.mp (by simpa only [hk, hi] using ca)

end Flood

end
end FourColor.Augment.Local.Port.Height
