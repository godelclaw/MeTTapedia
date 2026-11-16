import MettapediaFourColor.ExactFiveMatching
import MettapediaFourColor.NativeFiveCutHexagons

/-!
# Actual inward descent at a native cyclic five-cut

The next cut is formed by deleting the literal outer circuit from one
actual shore. Matching is supplied anew by cubic cyclic-five connectivity.
The new cut has exactly five edges and both actual cycle witnesses; its
chosen shore loses exactly ten original dual vertices. This is geometric
recognition progress, not a colouring reduction or a cylinder classification.
-/
namespace FourColor.ExactFivePeeling

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24CubicFourEdgeConnectedSides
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
theorem matching (cut : ExactSizedCyclicEdgeCut H 5) :
    ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : OrbitFace R,
      v ∈ e.val → v ∈ f.val → e = f := by
  have regular := (D).toRotationSystem_isCubic_iff.mp
    (graph_geometry rotation sphere (NativeFiveSixDual.low degrees)).spherical.cubic
  exact ExactFiveMatching.matching regular
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut

include sphere degrees in
theorem port_unique (cut : ExactSizedCyclicEdgeCut H 5) :
    Function.Injective (fun p : BoundaryDart (D).toRotationSystem cut.side => p.val.val.fst) :=
  NativeFiveShorePatch.port_unique_of_matching rotation sphere degrees cut
    (matching rotation sphere degrees cut)

include sphere degrees in
theorem shore_lower (cut : ExactSizedCyclicEdgeCut H 5) : 5 ≤ Nat.card {f // cut.side f} := by
  let base : BoundaryDart (D).toRotationSystem cut.side → {f // cut.side f} :=
    fun p => ⟨p.val.val.fst,p.val.property⟩
  have injective : Function.Injective base := by
    intro p q equal
    exact port_unique rotation sphere degrees cut (congrArg Subtype.val equal)
  have bound := Fintype.card_le_of_injective base injective
  have ports := NativeFiveShorePatch.port_count rotation sphere degrees cut
  simp only [← Nat.card_eq_fintype_card] at bound
  omega

include sphere degrees in
theorem ten_geometry (cut : ExactSizedCyclicEdgeCut H 5)
    (leftLarge : 6 ≤ Nat.card {f // cut.side f})
    (rightLarge : 6 ≤ Nat.card {f // ¬ cut.side f}) :
    ∃ left : BoundaryCycle D {f | cut.side f},
      ∃ right : BoundaryCycle D {f | ¬ cut.side f},
        left.walk.length = 10 ∧ right.walk.length = 10 ∧
        ∀ f ∈ ExactCutFaceBudget.faces D cut,
          (orbitFaceDarts (D).toRotationSystem f).card = 6 := by
  obtain ⟨left,right,budget⟩ := NativeFiveCutBoundaries.bounded_boundaries_of_matching
    rotation sphere degrees cut (matching rotation sphere degrees cut)
  have leftLower := NativeFiveCutLength.boundary_lower_ten_of_unique rotation sphere degrees
    cut (port_unique rotation sphere degrees cut) left leftLarge
  have rightLower := NativeFiveCutLength.boundary_lower_ten_of_unique rotation sphere degrees
    cut.compl (port_unique rotation sphere degrees cut.compl) right rightLarge
  have leftTen : left.walk.length = 10 := by omega
  have rightTen : right.walk.length = 10 := by omega
  exact ⟨left,right,leftTen,rightTen,
    NativeFiveCutHexagons.hexagonal_faces rotation sphere degrees cut left right leftTen rightTen⟩

include sphere degrees in
theorem interior_count (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f}) :
    Nat.card {f // PlanePatchInwardCut.interiorSide D _ boundary f} + boundary.walk.length =
      Nat.card {f // cut.side f} := by
  obtain ⟨patch,_,_⟩ := NativeFiveShorePatch.patch_geometry_of_unique rotation sphere degrees
    cut (port_unique rotation sphere degrees cut) boundary
  have partition := PatchInteriorDensity.vertex_partition (patchData D _ boundary)
  have outer := graph_outer_length D _ boundary
  rw [shore_fintype rotation sphere cut] at outer
  have perimeter : (boundaryVertices (patchData D _ boundary).toRotationSystem).card =
      boundary.walk.length := (patch.boundary_partition.trans patch.outer_length.symm).trans outer
  have innerEq : PlanePatchInwardCut.interiorSide D {f | cut.side f} boundary =
      fun f => ∃ inside : f ∈ ({f | cut.side f} : Set (OrbitFace R)),
        (⟨f,inside⟩ : {f | cut.side f}) ∉
          boundaryVertices (patchData D _ boundary).toRotationSystem := by
    unfold PlanePatchInwardCut.interiorSide
    rw [shore_fintype rotation sphere cut]
  let equivalence : {f // PlanePatchInwardCut.interiorSide D _ boundary f} ≃
      {f : {f | cut.side f} // f ∉ boundaryVertices (patchData D _ boundary).toRotationSystem} := {
    toFun := fun f => by
      have inner := (congrFun innerEq f.val).mp f.property
      exact ⟨⟨f.val,inner.choose⟩,inner.choose_spec⟩
    invFun := fun f => ⟨f.val.val,(congrFun innerEq f.val.val).mpr ⟨f.val.property,f.property⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have count := Nat.card_congr equivalence
  simp only [← Nat.card_eq_fintype_card] at partition
  rw [perimeter] at partition
  have same : Nat.card ({f | cut.side f} : Set (OrbitFace R)) = Nat.card {f // cut.side f} :=
    Nat.card_congr (Equiv.refl _)
  omega

include sphere degrees in
theorem inward (cut : ExactSizedCyclicEdgeCut H 5)
    (boundary : BoundaryCycle D {f | cut.side f})
    (large : 6 ≤ Nat.card {f // cut.side f}) (ten : boundary.walk.length = 10) :
    ∃ next : ExactSizedCyclicEdgeCut H 5,
      next.side = PlanePatchInwardCut.interiorSide D _ boundary ∧
      Nat.card {f // next.side f} + 10 = Nat.card {f // cut.side f} ∧
      Nat.card {f // next.side f} < Nat.card {f // cut.side f} := by
  obtain ⟨patch,_,ports⟩ := NativeFiveShorePatch.patch_geometry_of_unique rotation sphere degrees
    cut (port_unique rotation sphere degrees cut) boundary
  have budgetLemma := PlanePatchInwardCut.boundary_card_bound D _ boundary
  rw [shore_fintype rotation sphere cut] at budgetLemma
  have budget := budgetLemma patch
  rw [ports,ten] at budget
  let inner := PlanePatchInwardCut.interiorSide D _ boundary
  have inside := NativeFiveCutLength.interior_cycle_of_unique rotation sphere degrees cut
    (port_unique rotation sphere degrees cut) boundary large
  have outside : HasCycleOnSide H (fun f => ¬ inner f) :=
    cut.houtside_cycle.mono (fun _ notInside inside => notInside inside.choose)
  have lower := MatchingFiveShoreBridge.boundary_lower
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) inner inside outside
  have edges : GraphShoreIncidenceCount.edgeBoundary D {f | inner f} =
      crossingEdgeFinset H inner := by
    ext e
    exact (GraphShoreIncidenceCount.mem_edgeBoundary D _ e).trans
      (mem_crossingEdgeFinset_iff inner e).symm
  rw [edges] at budget
  let next : ExactSizedCyclicEdgeCut H 5 := {
    edgeCut := crossingEdgeFinset H inner
    side := inner
    hcut_eq := mem_crossingEdgeFinset_iff inner
    hcard_eq := by omega
    hinside_cycle := inside
    houtside_cycle := outside }
  have count := interior_count rotation sphere degrees cut boundary
  rw [ten] at count
  change Nat.card {f // inner f} + 10 = Nat.card {f // cut.side f} at count
  refine ⟨next,rfl,count,?_⟩
  change Nat.card {f // inner f} < Nat.card {f // cut.side f}
  omega

end
end FourColor.ExactFivePeeling
