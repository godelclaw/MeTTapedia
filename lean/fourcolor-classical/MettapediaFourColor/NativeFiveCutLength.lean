import MettapediaFourColor.FivePortInteriorDensity
import MettapediaFourColor.NativeFiveShorePatch
import Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut

/-!
# Exact native boundary lengths at an unfilled original five-cycle

Every nontrivial five-port shore has a cyclic strict interior. Its
actual inward boundary has at least five edges, while the port budget
is the outer length minus five. Thus both shore lengths are at least
ten; the already supplied joint budget forces equality on each side.
-/
namespace FourColor.NativeFiveCutLength

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumPerimeter NativeShoreGraphPatch PlanePatchCurvature
open NativeTriangularDual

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

private theorem shore_fintype (cut : ExactSizedCyclicEdgeCut H 5) :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

include sphere degrees in
theorem interior_cycle_of_unique (cut : ExactSizedCyclicEdgeCut H 5)
    (unique : Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst))
    (boundary : BoundaryCycle D {f | cut.side f}) (large : 6 ≤ Nat.card {f // cut.side f}) :
    HasCycleOnSide H (PlanePatchInwardCut.interiorSide D _ boundary) := by
  obtain ⟨patch,periods,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique
    rotation sphere degrees cut unique boundary
  have faceLower : ∀ f ∈ innerFaces (patchData D _ boundary).toRotationSystem,
      5 ≤ (orbitFaceDarts (patchData D _ boundary).toRotationSystem f).card := by
    intro f member
    rcases periods f member with five | six <;> omega
  have sourceLarge : 6 ≤ Nat.card ({f | cut.side f} : Set (OrbitFace R)) := by
    exact large
  have interiorEq : PlanePatchInwardCut.interiorSide D {f | cut.side f} boundary =
      fun f => ∃ inside : f ∈ ({f | cut.side f} : Set (OrbitFace R)),
        (⟨f,inside⟩ : {f | cut.side f}) ∉
          boundaryVertices (patchData D _ boundary).toRotationSystem := by
    unfold PlanePatchInwardCut.interiorSide
    rw [shore_fintype rotation sphere cut]
  rw [interiorEq]
  have sourceDarts := boundary.darts
  rw [shore_fintype rotation sphere cut] at sourceDarts
  obtain ⟨root,away,q,cycle,allAway⟩ := FivePortInteriorDensity.has_cycle_interior
    (patchData D _ boundary) patch faceLower (by omega) sourceLarge boundary.walk boundary.cycle
    sourceDarts
  let inclusion := (SimpleGraph.Embedding.induce (G := H) {f | cut.side f}).toHom
  refine ⟨root.val,⟨root.property,away⟩,q.map inclusion,
    cycle.map (fun _ _ same => Subtype.ext same),?_⟩
  intro f member
  have mapped : f ∈ q.support.map inclusion := q.support_map inclusion ▸ member
  obtain ⟨w,onCycle,equal⟩ := List.mem_map.mp mapped
  rw [← equal]
  exact ⟨w.property,allAway w onCycle⟩

include sphere degrees in
theorem interior_cycle (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d)))
    (boundary : BoundaryCycle D {f | cut.side f}) (large : 6 ≤ Nat.card {f // cut.side f}) :
    HasCycleOnSide H (PlanePatchInwardCut.interiorSide D _ boundary) :=
  interior_cycle_of_unique rotation sphere degrees cut
    (NativeFiveShorePatch.port_unique rotation sphere degrees C cut separates) boundary large

include sphere degrees in
theorem boundary_lower_ten_of_unique (cut : ExactSizedCyclicEdgeCut H 5)
    (unique : Function.Injective
      (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst))
    (boundary : BoundaryCycle D {f | cut.side f}) (large : 6 ≤ Nat.card {f // cut.side f}) :
    10 ≤ boundary.walk.length := by
  obtain ⟨patch,_,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique
    rotation sphere degrees cut unique boundary
  have budgetLemma := PlanePatchInwardCut.boundary_card_bound D _ boundary
  rw [shore_fintype rotation sphere cut] at budgetLemma
  have budget := budgetLemma patch
  rw [ports] at budget
  have inner := interior_cycle_of_unique rotation sphere degrees cut unique boundary large
  have outer : HasCycleOnSide H (fun f => ¬ PlanePatchInwardCut.interiorSide D _ boundary f) :=
    HasCycleOnSide.mono (fun _ outside inside => outside inside.choose) cut.houtside_cycle
  have lower := MatchingFiveShoreBridge.boundary_lower
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) _ inner outer
  have edges : GraphShoreIncidenceCount.edgeBoundary D
      {f | PlanePatchInwardCut.interiorSide D _ boundary f} =
      crossingEdgeFinset H (PlanePatchInwardCut.interiorSide D _ boundary) := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary D _ e).trans
      (mem_crossingEdgeFinset_iff _ e).symm
  rw [edges] at budget
  omega

include sphere degrees in
theorem boundary_lower_ten (C : cycleGraph 5 ↪g G) (cut : ExactSizedCyclicEdgeCut H 5)
    (separates : ∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
      (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
      (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d)))
    (boundary : BoundaryCycle D {f | cut.side f}) (large : 6 ≤ Nat.card {f // cut.side f}) :
    10 ≤ boundary.walk.length :=
  boundary_lower_ten_of_unique rotation sphere degrees cut
    (NativeFiveShorePatch.port_unique rotation sphere degrees C cut separates) boundary large

include sphere degrees in
theorem ten_boundaries (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      ∃ left : BoundaryCycle D {f | cut.side f},
        ∃ right : BoundaryCycle D {f | ¬ cut.side f},
          left.walk.length = 10 ∧ right.walk.length = 10 := by
  obtain ⟨cut,separates,leftSize,rightSize,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  obtain ⟨left,right,budget⟩ :=
    NativeFiveCutBoundaries.bounded_boundaries rotation sphere degrees C cut separates
  have leftLower := boundary_lower_ten rotation sphere degrees C cut separates left (by omega)
  have opposite (d : G.Dart) :
      ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.compl.side (dartOrbitFace R d) ∧ ¬ cut.compl.side (dartOrbitFace R d.symm)) ∨
        (cut.compl.side (dartOrbitFace R d.symm) ∧ ¬ cut.compl.side (dartOrbitFace R d)) := by
    change _ ↔ (¬ cut.side _ ∧ ¬¬ cut.side _) ∨ (¬ cut.side _ ∧ ¬¬ cut.side _)
    rw [separates]
    tauto
  have rightLower := boundary_lower_ten rotation sphere degrees C cut.compl opposite right (by
    change 6 ≤ Nat.card {f // ¬ cut.side f}
    omega)
  exact ⟨cut,separates,left,right,by omega,by omega⟩

end
end FourColor.NativeFiveCutLength
