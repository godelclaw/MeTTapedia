import MettapediaFourColor.ExactFivePeeling

/-!
# Exact boundary-edge saturation in a native inward five-cut step

The inward port map is a bijection, retaining both original endpoints.
At a ten-cycle with five old ports and five inward exits, boundary degree
conservation leaves exactly ten boundary edges. This rules out hidden
chords. Ordered first-return reversal remains a separate obligation.
-/
namespace FourColor.PatchBoundarySaturation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition NativeShoreGraphPatch
open L0NativeMinimumPerimeter PlanePatchCurvature
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

def inwardPortEquiv (side : Set V) (boundary : BoundaryCycle data side) :
    BoundaryDart data.toRotationSystem (PlanePatchInwardCut.interiorSide data side boundary) ≃
      BoundaryDart (patchData data side boundary).toRotationSystem
        (fun v => v ∉ boundaryVertices (patchData data side boundary).toRotationSystem) where
  toFun := PlanePatchInwardCut.inwardPort data side boundary
  invFun p :=
    ⟨⟨⟨(p.val.val.fst.val,p.val.val.snd.val),p.val.val.adj⟩,
      ⟨p.val.val.fst.property,p.val.property⟩⟩,fun inner => p.property inner.choose_spec⟩
  left_inv _ := by
    apply Subtype.ext
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    rfl
  right_inv _ := by
    apply Subtype.ext
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    rfl

theorem boundary_edges_eq (patch : Patch data.toRotationSystem)
    (saturated : Nat.card (BoundaryDart data.toRotationSystem
      (fun v => v ∉ boundaryVertices data.toRotationSystem)) +
      (degreeTwo data.toRotationSystem).card = (boundaryVertices data.toRotationSystem).card) :
    Nat.card (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet =
      (boundaryVertices data.toRotationSystem).card := by
  have balance := PatchInteriorDensity.boundary_retained_balance data patch
  have partition := Fintype.card_congr (retainedDartEquivInternalSumBoundary
    data.toRotationSystem (· ∈ (boundaryVertices data.toRotationSystem : Set V)))
  rw [Fintype.card_sum,GraphShoreIncidenceCount.internal_card data] at partition
  have opposite := Fintype.card_congr
    (GraphShoreIncidenceCount.oppositeBoundary data (boundaryVertices data.toRotationSystem : Set V))
  simp only [← Nat.card_eq_fintype_card] at partition opposite balance
  have retainedEq : Nat.card (RetainedDart data.toRotationSystem
      (· ∈ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (RetainedDart data.toRotationSystem
        (fun v => v ∈ boundaryVertices data.toRotationSystem)) := Nat.card_congr (Equiv.refl _)
  have boundaryEq : Nat.card (BoundaryDart data.toRotationSystem
      (fun v => v ∉ (boundaryVertices data.toRotationSystem : Set V))) =
      Nat.card (BoundaryDart data.toRotationSystem
        (fun v => v ∉ boundaryVertices data.toRotationSystem)) := Nat.card_congr (Equiv.refl _)
  omega

theorem edges_exhausted (p : G.Walk data.outer.fst data.outer.fst) (cycle : p.IsCycle)
    (darts : p.darts = faceOrbitDarts data data.outer)
    (count : Nat.card (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet =
      p.length) :
    ∀ e : (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet,
      Sym2.map Subtype.val e.val ∈ p.edges := by
  have endpoints (d : G.Dart) (member : d ∈ p.darts) :
      d.fst ∈ boundaryVertices data.toRotationSystem ∧
      d.snd ∈ boundaryVertices data.toRotationSystem := by
    have outer : d ∈ outerDarts data.toRotationSystem := by
      apply (mem_orbitFaceDarts_iff data.toRotationSystem _ d).mpr
      apply (mem_faceOrbitDarts_iff data data.outer d).mp
      rw [← darts]
      exact member
    refine ⟨Finset.mem_image.mpr ⟨d,outer,rfl⟩,?_⟩
    exact Finset.mem_image.mpr ⟨data.toRotationSystem.phi d,
      (outer_phi_iff (RS := data.toRotationSystem) d).mpr outer,
      data.toRotationSystem.vert_phi_eq_vert_alpha d⟩
  let encode : {d : G.Dart // d ∈ p.darts} →
      (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet := fun d =>
    ⟨s(⟨d.val.fst,(endpoints d.val d.property).1⟩,
      ⟨d.val.snd,(endpoints d.val d.property).2⟩),d.val.adj⟩
  have nodup := cycle.isTrail.edges_nodup
  change (p.darts.map SimpleGraph.Dart.edge).Nodup at nodup
  have injective : Function.Injective encode := by
    intro a b equal
    apply Subtype.ext
    apply List.inj_on_of_nodup_map nodup a.property b.property
    exact congrArg
      (fun e : (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet =>
        Sym2.map Subtype.val e.val) equal
  have dartNodup := List.Nodup.of_map _ nodup
  let membership : {d : G.Dart // d ∈ p.darts} ≃ {d : G.Dart // d ∈ p.darts.toFinset} := {
    toFun := fun d => ⟨d.val,List.mem_toFinset.mpr d.property⟩
    invFun := fun d => ⟨d.val,List.mem_toFinset.mp d.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have sourceCount : Fintype.card {d : G.Dart // d ∈ p.darts} = p.length := by
    calc
      _ = Fintype.card {d : G.Dart // d ∈ p.darts.toFinset} := Fintype.card_congr membership
      _ = p.darts.toFinset.card := Fintype.card_coe _
      _ = p.darts.length := List.toFinset_card_of_nodup dartNodup
      _ = p.length := SimpleGraph.Walk.length_darts _
  have sameCount : Fintype.card {d : G.Dart // d ∈ p.darts} =
      Fintype.card (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet := by
    rw [sourceCount,← Nat.card_eq_fintype_card,count]
  have surjective := (Fintype.bijective_iff_injective_and_card encode).mpr ⟨injective,sameCount⟩
  intro e
  obtain ⟨d,equal⟩ := surjective.2 e
  have ambient := congrArg
    (fun e : (G.induce (boundaryVertices data.toRotationSystem : Set V)).edgeSet =>
      Sym2.map Subtype.val e.val) equal
  change d.val.edge = Sym2.map Subtype.val e.val at ambient
  rw [← ambient]
  exact List.mem_map.mpr ⟨d.val,d.property,rfl⟩

end
end FourColor.PatchBoundarySaturation

namespace FourColor.FiveCutLayerBoundary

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
theorem ten_boundary_edges (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    Nat.card (((H).induce {f | cut.side f}).induce
      (boundaryVertices (patchData D _ boundary).toRotationSystem : Set _)).edgeSet = 10 := by
  obtain ⟨patch,_,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique rotation sphere degrees
    cut (ExactFivePeeling.port_unique rotation sphere degrees cut) boundary
  obtain ⟨next,inside,_,_⟩ := ExactFivePeeling.inward rotation sphere degrees cut boundary large ten
  have count := NativeFiveShorePatch.port_count rotation sphere degrees next
  rw [inside] at count
  have equivalent := Nat.card_congr (PatchBoundarySaturation.inwardPortEquiv D _ boundary)
  rw [shore_fintype rotation sphere cut] at equivalent
  have internalPorts : Nat.card (BoundaryDart (patchData D _ boundary).toRotationSystem
      (fun v => v ∉ boundaryVertices (patchData D _ boundary).toRotationSystem)) = 5 := by
    omega
  have outer := graph_outer_length D _ boundary
  rw [shore_fintype rotation sphere cut,ten] at outer
  have perimeter : (boundaryVertices (patchData D _ boundary).toRotationSystem).card = 10 :=
    (patch.boundary_partition.trans patch.outer_length.symm).trans outer
  have saturated := PatchBoundarySaturation.boundary_edges_eq (patchData D _ boundary) patch
    (by rw [internalPorts,ports,perimeter])
  exact saturated.trans perimeter

include sphere degrees in
theorem no_hidden_boundary_edges (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    ∀ e : (((H).induce {f | cut.side f}).induce
      (boundaryVertices (patchData D _ boundary).toRotationSystem : Set _)).edgeSet,
      Sym2.map Subtype.val e.val ∈ boundary.walk.edges := by
  have sourceDarts := boundary.darts
  rw [shore_fintype rotation sphere cut] at sourceDarts
  exact PatchBoundarySaturation.edges_exhausted (patchData D _ boundary) boundary.walk
    boundary.cycle sourceDarts
    ((ten_boundary_edges rotation sphere degrees cut boundary large ten).trans ten.symm)

end
end FourColor.FiveCutLayerBoundary
