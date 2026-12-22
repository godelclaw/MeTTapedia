import MettapediaFourColor.NativeFaceSideRotation

/-!
# Connected facial shores inherit native spherical geometry

First-return planarity applies to the actual retained edge occurrences.
Together with connectedness, the inherited cyclic vertex rotations and
the triangular cap law give an actual smaller spherical map.
-/
namespace FourColor.NativeFaceSidePlanarity

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24SeamFaceArc GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24MapEulerBound GoertzelV24InvolutionEdgeList
open GoertzelV24RotationMultigraphAdapter GoertzelV24PermutationOrbitSurgery
open GoertzelV24StellarDualStructure
open PlanarMapBoundaryRestriction GoertzelV24ConnectedMapEulerBound
open EulerianSphere EmbeddedPermutationCore EmbeddedCorePlanarity
open PermutationFirstReturnRestriction NativeFaceSideRotation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (side : OrbitFace R → Prop)

def embedding : Dart R side ↪ R.D := ⟨Subtype.val,Subtype.val_injective⟩

theorem returnCode_subtype : returnCode R.rho (embedding R side) =
    nextHitPerm R.rho (keep R side) := by
  apply Equiv.ext
  intro x
  let e := embedding R side
  let p := R.rho
  let mark := e.toEquivRange x
  let n := firstPositiveHitTime p (· ∈ Set.range e) mark.val mark.property
  have range_iff (y : R.D) : y ∈ Set.range e ↔ keep R side y := by
    exact ⟨fun ⟨z,equal⟩ => equal ▸ z.property,fun kept => ⟨⟨y,kept⟩,rfl⟩⟩
  symm
  apply nextHit_eq_of_returnArc p (keep R side) x (returnCode p e x)
  refine ⟨firstPositiveHitTime_pos p (· ∈ Set.range e) mark.val mark.property,?_,?_⟩
  · exact (returnCode_apply p e x).symm
  · intro i positive early member
    exact not_hit_before_firstPositiveHitTime p (· ∈ Set.range e) mark.val mark.property
      positive early ((range_iff _).mpr member)

theorem euler (geometry : Geometry R) (outer : Dart R side)
    (connected : (rotationPrimalGraph (rotation R side outer)).Connected) :
    (Fintype.card (Vertex R side) : ℤ) -
      Fintype.card (EulerianDartDeletion.Edge R (keep R side)) +
        Fintype.card (OrbitFace (rotation R side outer)) = 2 := by
  let S := rotation R side outer
  let edges := edgeList S.alpha
  have product : swapProduct edges = S.alpha := swapProduct_edgeList _ S.alpha_involutive
  have count : edges.length = Fintype.card (EulerianDartDeletion.Edge R (keep R side)) := by
    rw [length_edgeList_eq_orbitCount S.alpha S.alpha_involutive S.alpha_fixfree,
      orbitCount_alpha_eq_card_edge S]
  have plane : PlaneEdges S.rho edges := by
    have ambient := EulerianSpherePlanarity.embedded R geometry (embedding R side) edges
      (by intro i; rw [product]; rfl)
      (by rw [count]; exact S.card_darts_eq_twice_card_edges.symm)
      (edgeList_fst_ne_snd S.alpha)
    have inherited := plane_return R.rho (embedding R side) edges
      (edgeList_fst_ne_snd S.alpha) ambient
    rw [returnCode_subtype] at inherited
    exact inherited
  exact InducedSphericalRotation.euler_of_plane S connected
    (EulerianDartDeletion.cyclic R (keep R side) (closed R side) geometry outer)
    edges product count plane

theorem geometry (old : Geometry R) (outer : Dart R side)
    (connected : (rotationPrimalGraph (rotation R side outer)).Connected)
    (cut : Finset E) (separates : Cut R side cut) (three : cut.card = 3) :
    Geometry (rotation R side outer) :=
  ⟨connected,EulerianDartDeletion.cyclic R (keep R side) (closed R side) old outer,
    euler R side old outer connected,EulerianDartGeometry.triangles_of_cube _
      (NativeFaceSideRotation.cube R side cut separates old three)⟩

end
end FourColor.NativeFaceSidePlanarity
