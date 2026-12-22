import MettapediaFourColor.PortBoundaryOrder
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Neighbours of an old degree-two port remain on its actual boundary

The supplied simple cycle already uses both retained neighbours of each
old port. Consequently an inward edge cannot end at an old port. These
facts retain actual vertices and adjacency rather than only a port count.
-/
namespace FourColor.BoundaryCycleNeighbours

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter NativeShoreGraphPatch
open NativeShorePlanePatch InducedShoreRotation PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)

theorem dart_outer (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) :
    d ∈ outerDarts (patchData data side boundary).toRotationSystem := by
  apply (mem_orbitFaceDarts_iff (patchData data side boundary).toRotationSystem _ d).mpr
  apply (mem_faceOrbitDarts_iff (patchData data side boundary) boundary.root d).mp
  change d ∈ faceOrbitDarts (inducedData data side boundary.outer) boundary.root
  rw [← boundary.darts]
  exact member

theorem support_boundary (boundary : BoundaryCycle data side) (v : side)
    (member : v ∈ boundary.walk.support) :
    v ∈ boundaryVertices (patchData data side boundary).toRotationSystem := by
  rw [← boundary.walk.map_fst_darts_append] at member
  rcases List.mem_append.mp member with first | last
  · obtain ⟨d,onBoundary,rfl⟩ := List.mem_map.mp first
    exact Finset.mem_image.mpr ⟨d,dart_outer data side boundary d onBoundary,rfl⟩
  · have same := List.mem_singleton.mp last
    subst v
    apply Finset.mem_image.mpr
    refine ⟨boundary.root,?_,rfl⟩
    apply (mem_orbitFaceDarts_iff (patchData data side boundary).toRotationSystem _ _).mpr
    rfl

theorem neighbour_stays (boundary : BoundaryCycle data side) (v w : side)
    (member : v ∈ boundary.walk.support) (degree : (G.induce side).degree v = 2)
    (adjacent : G.Adj v.val w.val) :
    w ∈ boundaryVertices (patchData data side boundary).toRotationSystem := by
  have full : boundary.walk.toSubgraph.neighborSet v = (G.induce side).neighborSet v := by
    apply Set.eq_of_subset_of_ncard_le (boundary.walk.toSubgraph.neighborSet_subset _)
    rw [boundary.cycle.ncard_neighborSet_toSubgraph_eq_two member,
      Set.ncard_eq_toFinset_card']
    exact degree.le
  have onCycle : w ∈ boundary.walk.toSubgraph.neighborSet v := by
    rw [full]
    exact adjacent
  exact support_boundary data side boundary w
    (boundary.walk.mem_verts_toSubgraph.mp
      (boundary.walk.toSubgraph.neighborSet_subset_verts _ onCycle))

theorem port_degree_two (boundary : BoundaryCycle data side)
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (p : BoundaryDart data.toRotationSystem (· ∈ side)) :
    (G.induce side).degree ⟨p.val.val.fst,p.val.property⟩ = 2 := by
  let v := portVertex data side boundary p
  have two := portVertex_degree_two data side boundary sphere unique p
  have transported := PlanePatchExactTransport.degree_card
    (patchMap data side boundary) (patchData data side boundary).toRotationSystem
    (dartEquiv data side) (vertexEquiv data side noIsolated)
    (dart_vertex data side boundary.outer noIsolated) v
  have graphDegree := EulerianSimpleColouring.degree (G.induce side)
    (patchData data side boundary) (vertexEquiv data side noIsolated v)
  exact graphDegree.symm.trans (transported.symm.trans two)

theorem inward_target_boundary (boundary : BoundaryCycle data side)
    (p : BoundaryDart data.toRotationSystem (PlanePatchInwardCut.interiorSide data side boundary)) :
    ∃ inside : p.val.val.snd ∈ side,
      (⟨p.val.val.snd,inside⟩ : side) ∈
        boundaryVertices (patchData data side boundary).toRotationSystem := by
  have inside := PlanePatchInwardCut.interior_adj_stays data side boundary
    p.val.property p.val.val.adj
  refine ⟨inside,?_⟩
  by_contra away
  exact p.property ⟨inside,away⟩

theorem inward_target_ne_port (boundary : BoundaryCycle data side)
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (p : BoundaryDart data.toRotationSystem (PlanePatchInwardCut.interiorSide data side boundary))
    (q : BoundaryDart data.toRotationSystem (· ∈ side)) : p.val.val.snd ≠ q.val.val.fst := by
  intro equal
  obtain ⟨d,member,based⟩ := boundary.ports q
  let old : side := ⟨q.val.val.fst,q.val.property⟩
  let inner : side := ⟨p.val.val.fst,p.val.property.choose⟩
  have oldOn : old ∈ boundary.walk.support := by
    have on := boundary.walk.dart_fst_mem_support_of_mem_darts member
    have same : d.fst = old := Subtype.ext based
    exact same ▸ on
  have degree := port_degree_two data side boundary sphere noIsolated unique q
  have adjacent : G.Adj old.val inner.val := by
    have adj := p.val.val.adj.symm
    rw [equal] at adj
    exact adj
  have stays := neighbour_stays data side boundary old inner oldOn degree adjacent
  exact p.val.property.choose_spec stays

theorem boundary_not_interior (boundary : BoundaryCycle data side) (v : side)
    (onBoundary : v ∈ boundaryVertices (patchData data side boundary).toRotationSystem) :
    ¬ PlanePatchInwardCut.interiorSide data side boundary v.val := by
  rintro ⟨inside,away⟩
  exact away onBoundary

theorem dart_not_interior (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) :
    ¬ PlanePatchInwardCut.interiorSide data side boundary d.fst.val ∧
      ¬ PlanePatchInwardCut.interiorSide data side boundary d.snd.val := by
  exact ⟨boundary_not_interior data side boundary d.fst
      (support_boundary data side boundary _
        (boundary.walk.dart_fst_mem_support_of_mem_darts member)),
    boundary_not_interior data side boundary d.snd
      (support_boundary data side boundary _
        (boundary.walk.dart_snd_mem_support_of_mem_darts member))⟩

theorem port_neighbour_not_interior (boundary : BoundaryCycle data side)
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (p : BoundaryDart data.toRotationSystem (· ∈ side)) (w : V) (adjacent : G.Adj p.val.val.fst w) :
    ¬ PlanePatchInwardCut.interiorSide data side boundary w := by
  intro inner
  have portAway : ¬ PlanePatchInwardCut.interiorSide data side boundary p.val.val.fst :=
    boundary_not_interior data side boundary ⟨p.val.val.fst,p.val.property⟩
      (port_base_mem_boundary data side boundary p)
  let incoming : BoundaryDart data.toRotationSystem
      (PlanePatchInwardCut.interiorSide data side boundary) :=
    ⟨⟨⟨(w,p.val.val.fst),adjacent.symm⟩,inner⟩,portAway⟩
  exact inward_target_ne_port data side boundary sphere noIsolated unique incoming p rfl

end
end FourColor.BoundaryCycleNeighbours

namespace FourColor.InwardPortRoles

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

private theorem shore_fintype (cut : ExactSizedCyclicEdgeCut H 5) :
    GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
      (fun f : OrbitFace R => f ∈ ({f | cut.side f} : Set _)) =
    (inferInstance : Fintype ({f | cut.side f} : Set (OrbitFace R))) := Subsingleton.elim _ _

include sphere degrees in
theorem target_boundary (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (p : BoundaryDart (D).toRotationSystem (PlanePatchInwardCut.interiorSide D _ boundary)) :
    ∃ inside : cut.side p.val.val.snd,
      (⟨p.val.val.snd,inside⟩ : {f | cut.side f}) ∈
        boundaryVertices (patchData D _ boundary).toRotationSystem := by
  have original := BoundaryCycleNeighbours.inward_target_boundary D _ boundary p
  rw [shore_fintype rotation sphere cut] at original
  exact original

include sphere degrees in
theorem target_ne_port (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (p : BoundaryDart (D).toRotationSystem (PlanePatchInwardCut.interiorSide D _ boundary))
    (q : BoundaryDart (D).toRotationSystem cut.side) : p.val.val.snd ≠ q.val.val.fst := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  have noIsolated := InducedShoreRotation.no_isolated_of_connected_cycle
    {f | cut.side f} shores.1 cut.hinside_cycle
  exact BoundaryCycleNeighbours.inward_target_ne_port D _ boundary geometry noIsolated
    (ExactFivePeeling.port_unique rotation sphere degrees cut) p q

include sphere degrees in
theorem target_injective (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    Function.Injective (fun p : BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ boundary) => p.val.val.snd) := by
  obtain ⟨next,inside,_,_⟩ := ExactFivePeeling.inward rotation sphere degrees cut boundary large ten
  let reverse (p : BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ boundary)) :
      BoundaryDart (D).toRotationSystem next.compl.side :=
    ⟨⟨p.val.val.symm,by change ¬ next.side p.val.val.snd; rw [inside]; exact p.property⟩,
      by change ¬¬ next.side p.val.val.fst; rw [inside]; exact not_not_intro p.val.property⟩
  intro p q same
  have swapped : reverse p = reverse q := ExactFivePeeling.port_unique rotation sphere degrees
    next.compl same
  have actual := congrArg (fun p : BoundaryDart (D).toRotationSystem next.compl.side =>
    p.val.val.symm) swapped
  exact Subtype.ext (Subtype.ext actual)

include sphere degrees in
theorem boundary_partition (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    let old : Finset (OrbitFace R) := Finset.univ.image
      (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst)
    let new : Finset (OrbitFace R) := Finset.univ.image
      (fun p : BoundaryDart (D).toRotationSystem
        (PlanePatchInwardCut.interiorSide D _ boundary) => p.val.val.snd)
    let whole := (boundaryVertices (patchData D _ boundary).toRotationSystem).image Subtype.val
    Disjoint old new ∧ old ∪ new = whole := by
  let old : Finset (OrbitFace R) := Finset.univ.image
    (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst)
  let new : Finset (OrbitFace R) := Finset.univ.image
    (fun p : BoundaryDart (D).toRotationSystem
      (PlanePatchInwardCut.interiorSide D _ boundary) => p.val.val.snd)
  let whole := (boundaryVertices (patchData D _ boundary).toRotationSystem).image Subtype.val
  change Disjoint old new ∧ old ∪ new = whole
  have oldSubset : old ⊆ whole := by
    intro v member
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp member
    have on := port_base_mem_boundary D _ boundary p
    rw [shore_fintype rotation sphere cut] at on
    exact Finset.mem_image.mpr ⟨⟨p.val.val.fst,p.val.property⟩,on,rfl⟩
  have newSubset : new ⊆ whole := by
    intro v member
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inside,on⟩ := target_boundary rotation sphere degrees cut boundary p
    exact Finset.mem_image.mpr ⟨⟨p.val.val.snd,inside⟩,on,rfl⟩
  have disjoint : Disjoint old new := by
    rw [Finset.disjoint_left]
    intro v oldMember newMember
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp oldMember
    obtain ⟨p,_,same⟩ := Finset.mem_image.mp newMember
    exact target_ne_port rotation sphere degrees cut boundary p q same
  have oldCount : old.card = 5 := by
    rw [Finset.card_image_of_injective _ (ExactFivePeeling.port_unique rotation sphere degrees cut)]
    simpa only [Finset.card_univ,← Nat.card_eq_fintype_card] using
      NativeFiveShorePatch.port_count rotation sphere degrees cut
  obtain ⟨next,inside,_,_⟩ := ExactFivePeeling.inward rotation sphere degrees cut boundary large ten
  have inwardCount := NativeFiveShorePatch.port_count rotation sphere degrees next
  rw [inside] at inwardCount
  have newCount : new.card = 5 := by
    rw [Finset.card_image_of_injective _
      (target_injective rotation sphere degrees cut boundary large ten)]
    simpa only [Finset.card_univ,← Nat.card_eq_fintype_card] using inwardCount
  obtain ⟨patch,_,_⟩ := NativeFiveShorePatch.patch_geometry_of_unique rotation sphere degrees
    cut (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary
  have outer := graph_outer_length D _ boundary
  rw [shore_fintype rotation sphere cut,ten] at outer
  have perimeter : (boundaryVertices (patchData D _ boundary).toRotationSystem).card = 10 :=
    (patch.boundary_partition.trans patch.outer_length.symm).trans outer
  have wholeCount : whole.card = 10 :=
    (Finset.card_image_of_injective _ Subtype.val_injective).trans perimeter
  refine ⟨disjoint,Finset.eq_of_subset_of_card_le (Finset.union_subset oldSubset newSubset) ?_⟩
  rw [Finset.card_union_of_disjoint disjoint,oldCount,newCount,wholeCount]

end
end FourColor.InwardPortRoles
