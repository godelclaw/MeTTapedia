import MettapediaFourColor.NativeReversedFiveInterface

/-!
# The last fifteen-vertex shore has six pentagonal inner faces

Euler and the five-port boundary curvature determine the entire small
shore without enumerating graphs. Six inner faces carry curvature six;
with only pentagons and hexagons, each must be pentagonal.
-/
namespace FourColor.FifteenPortPentagons

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

theorem inner_faces (patch : Patch R) (vertices : Nat.card V = 15)
    (ports : (degreeTwo R).card = 5) (perimeter : (outerDarts R).card = 10)
    (periods : ∀ f ∈ innerFaces R,
      (orbitFaceDarts R f).card = 5 ∨ (orbitFaceDarts R f).card = 6) :
    ∀ f ∈ innerFaces R, (orbitFaceDarts R f).card = 5 := by
  have vertexCount : Fintype.card V = 15 := by
    rwa [← Nat.card_eq_fintype_card]
  have degree := patch.degree_sum
  rw [ports,vertexCount] at degree
  have dartCount : Fintype.card R.D = 40 := by omega
  have dartEdges := R.card_darts_eq_twice_card_edges
  have edgeCount : Fintype.card E = 20 := by omega
  have euler := patch.euler
  rw [vertexCount,edgeCount] at euler
  have faceCount : Fintype.card (OrbitFace R) = 7 := by omega
  have innerCount : (innerFaces R).card = 6 := by
    simp [innerFaces,faceCount]
  have outerCount := patch.outer_length
  rw [perimeter,ports] at outerCount
  have boundaryCount : (boundaryThree R).card = 5 := by omega
  have balance := patch.pentagon_balance periods
  rw [ports,boundaryCount] at balance
  have pentagonCount : (pentagons R).card = 6 := by omega
  have subset : pentagons R ⊆ innerFaces R := Finset.filter_subset _ _
  have equal : pentagons R = innerFaces R :=
    Finset.eq_of_subset_of_card_le subset (by omega)
  intro f member
  have pentagonal : f ∈ pentagons R := equal.symm ▸ member
  exact (Finset.mem_filter.mp pentagonal).2

end
end FourColor.FifteenPortPentagons

namespace FourColor.NativeFifteenPentagons

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter
open NativeShoreGraphPatch PlanePatchCurvature NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem inner_faces (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (small : Nat.card {f // cut.side f} = 15) (ten : boundary.walk.length = 10) :
    ∀ f ∈ innerFaces (patchData D _ boundary).toRotationSystem,
      (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card = 5 := by
  obtain ⟨patch,periods,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique
    rotation sphere degrees cut (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary
  have outer := graph_outer_length D _ boundary
  have shoreType :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
      (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _
  rw [shoreType,ten] at outer
  exact FifteenPortPentagons.inner_faces _ patch small ports outer periods

include sphere degrees in
theorem original_face (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (small : Nat.card {f // cut.side f} = 15) (ten : boundary.walk.length = 10)
    (d : (H).Dart)
    (inside : PlanePatchInwardCut.interiorSide D {f | cut.side f} boundary d.fst) :
    ((D).toRotationSystem.faceOrbit d).card = 5 := by
  have target := PlanePatchInwardCut.interior_adj_stays D _ boundary inside d.adj
  let q : ((H).induce {f | cut.side f}).Dart :=
    ⟨(⟨d.fst,inside.choose⟩,⟨d.snd,target⟩),d.adj⟩
  have shoreType :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
      (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _
  have different :
      dartOrbitFace (InducedShoreRotation.inducedData D _ boundary.outer).toRotationSystem q ≠
      dartOrbitFace (InducedShoreRotation.inducedData D _ boundary.outer).toRotationSystem
        boundary.root := by
    intro equal
    have sourceDarts := boundary.darts
    rw [shoreType] at sourceDarts
    have member : q ∈ boundary.walk.darts := by
      rw [sourceDarts]
      exact (GoertzelV24OrbitFaceWalk.mem_faceOrbitDarts_iff
        (InducedShoreRotation.inducedData D _ boundary.outer) boundary.root q).mpr equal
    exact (BoundaryCycleNeighbours.dart_not_interior D _ boundary q member).1 inside
  have pentagonal := inner_faces rotation sphere degrees cut boundary small ten
    (dartOrbitFace (patchData D _ boundary).toRotationSystem q)
    (Finset.mem_erase.mpr ⟨different,Finset.mem_univ _⟩)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at pentagonal
  have count := NativeFiveShorePatch.port_count rotation sphere degrees cut
  obtain ⟨reference⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart (D).toRotationSystem cut.side) by
      rw [← Nat.card_eq_fintype_card,count]
      decide)
  have transport := ShoreInnerFaceTransport.boundary_induced_face_length D _ boundary
    reference q
  rw [shoreType] at transport
  have actual := transport different
  dsimp only [InducedShoreRotation.dartEquiv] at actual
  exact actual.symm.trans pentagonal

end
end FourColor.NativeFifteenPentagons
