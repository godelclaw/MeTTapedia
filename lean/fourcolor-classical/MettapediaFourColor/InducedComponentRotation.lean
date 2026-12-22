import MettapediaFourColor.InducedSphericalRotation
import Mettapedia.GraphTheory.FourColor.PermutationFirstReturnRestriction

/-!
# Exact first returns on an induced component

Restricting a second time to a union of retained components does not change
any retained rotation or face step. The proof follows the same actual
ambient return arc; no new embedding is chosen.
-/
namespace FourColor.InducedComponentRotation
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation EmbeddedPermutationCore
open GoertzelV24SeamFaceArc GoertzelV24BoundaryFaceReturnProfile
open GoertzelV24OrderedCutFaceReturnProfile GoertzelV24RetainedRegionBoundaryOrder
open PermutationFirstReturnRestriction

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (rotation : Data G) (s t : Finset V)
  (subset : t ⊆ s)

theorem range_iff (d : G.Dart) :
    d ∈ Set.range (InducedSphericalRotation.dartEmbedding G s) ↔ d.fst ∈ s ∧ d.snd ∈ s := by
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e.fst.property,e.snd.property⟩
  · rintro ⟨first,last⟩
    exact ⟨⟨(⟨d.fst,first⟩,⟨d.snd,last⟩),d.adj⟩,rfl⟩

def includeDart (d : (G.induce (t : Set V)).Dart) : (G.induce (s : Set V)).Dart :=
  ⟨(⟨d.fst.val,subset d.fst.property⟩,⟨d.snd.val,subset d.snd.property⟩),d.adj⟩

variable (outerS : (G.induce (s : Set V)).Dart)
  (outerT : (G.induce (t : Set V)).Dart)
  (closed : ∀ v ∈ t, ∀ w ∈ s, G.Adj v w → w ∈ t)

include closed in
theorem vertex_step (d : (G.induce (t : Set V)).Dart) :
    InducedSphericalRotation.dartEmbedding G t
      ((InducedSphericalRotation.data G rotation t outerT).vertexRotation d) =
    InducedSphericalRotation.dartEmbedding G s
      ((InducedSphericalRotation.data G rotation s outerS).vertexRotation
        (includeDart G s t subset d)) := by
  let e := InducedSphericalRotation.dartEmbedding G s
  let f := InducedSphericalRotation.dartEmbedding G t
  let big := fun q => q ∈ Set.range e
  let small := fun q => q ∈ Set.range f
  let x := includeDart G s t subset d
  let y := (InducedSphericalRotation.data G rotation s outerS).vertexRotation x
  have source : y.fst.val = d.fst.val :=
    congrArg Subtype.val ((InducedSphericalRotation.data G rotation s outerS).vertexRotation_fst x)
  have ySmall : small (e y) := by
    apply (range_iff G t (e y)).mpr
    constructor
    · change y.fst.val ∈ t
      rw [source]
      exact d.fst.property
    · apply closed d.fst.val d.fst.property y.snd.val y.snd.property
      have edge : G.Adj y.fst.val y.snd.val := y.adj
      rwa [source] at edge
  have smaller : ∀ q, small q → big q := by
    intro q h
    obtain ⟨first,last⟩ := (range_iff G t q).mp h
    exact (range_iff G s q).mpr ⟨subset first,subset last⟩
  let n := firstPositiveHitTime rotation.vertexRotation big (e x) (Set.mem_range_self x)
  have endpoint : (rotation.vertexRotation^n) (f d) = e y := by
    have same := returnCode_apply rotation.vertexRotation e x
    exact same.symm
  have arc : ReturnArc rotation.vertexRotation small (f d) (e y) n := by
    refine ⟨firstPositiveHitTime_pos rotation.vertexRotation big (e x) (Set.mem_range_self x),
      endpoint,?_⟩
    intro j positive before hit
    exact not_hit_before_firstPositiveHitTime rotation.vertexRotation big (e x)
      (Set.mem_range_self x) positive before (smaller _ hit)
  have next := nextHit_eq_of_returnArc rotation.vertexRotation small
    ⟨f d,Set.mem_range_self d⟩ ⟨e y,ySmall⟩ arc
  have same := returnCode_apply rotation.vertexRotation f d
  change f ((InducedSphericalRotation.data G rotation t outerT).vertexRotation d) =
    (nextHitPerm rotation.vertexRotation small ⟨f d,Set.mem_range_self d⟩).val at same
  rw [next] at same
  exact same

include closed in
theorem face_step (d : (G.induce (t : Set V)).Dart) :
    includeDart G s t subset
      ((InducedSphericalRotation.data G rotation t outerT).toRotationSystem.phi d) =
    (InducedSphericalRotation.data G rotation s outerS).toRotationSystem.phi
      (includeDart G s t subset d) := by
  apply (InducedSphericalRotation.dartEmbedding G s).injective
  exact vertex_step G rotation s t subset outerS outerT closed d.symm

end
end FourColor.InducedComponentRotation
