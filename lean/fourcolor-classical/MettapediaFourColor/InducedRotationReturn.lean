import MettapediaFourColor.InducedComponentRotation

/-!
# Explicit return arcs determine the literal induced rotation

The actual induced spherical rotation uses the first retained dart in each
ambient cyclic order. A prescribed arc, including the absence of intermediate
retained darts, determines this successor without any connectedness premise.
-/
namespace FourColor.InducedRotationReturn
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation EmbeddedPermutationCore PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (rotation : Data G) (keep : Finset V)
  (outer : (G.induce (keep : Set V)).Dart)

theorem next_of_arc (a b : (G.induce (keep : Set V)).Dart) {n : ℕ}
    (arc : ReturnArc rotation.vertexRotation
      (fun q => q ∈ Set.range (InducedSphericalRotation.dartEmbedding G keep))
      (InducedSphericalRotation.dartEmbedding G keep a)
      (InducedSphericalRotation.dartEmbedding G keep b) n) :
    (InducedSphericalRotation.data G rotation keep outer).vertexRotation a = b := by
  let embed := InducedSphericalRotation.dartEmbedding G keep
  have next := nextHit_eq_of_returnArc rotation.vertexRotation (fun q => q ∈ Set.range embed)
    ⟨embed a,Set.mem_range_self a⟩ ⟨embed b,Set.mem_range_self b⟩ arc
  have same := returnCode_apply rotation.vertexRotation embed a
  change embed ((InducedSphericalRotation.data G rotation keep outer).vertexRotation a) =
    (nextHitPerm rotation.vertexRotation (fun q => q ∈ Set.range embed)
      ⟨embed a,Set.mem_range_self a⟩).val at same
  rw [next] at same
  exact embed.injective same

theorem next_three (a b : (G.induce (keep : Set V)).Dart) (first second : G.Dart)
    (one : rotation.vertexRotation (InducedSphericalRotation.dartEmbedding G keep a) = first)
    (two : rotation.vertexRotation first = second)
    (three : rotation.vertexRotation second = InducedSphericalRotation.dartEmbedding G keep b)
    (first_deleted : first.snd ∉ keep) (second_deleted : second.snd ∉ keep) :
    (InducedSphericalRotation.data G rotation keep outer).vertexRotation a = b := by
  apply next_of_arc G rotation keep outer a b (n := 3)
  refine ⟨by decide,?_,?_⟩
  · simpa only [pow_succ',pow_zero,Perm.mul_apply,Perm.one_apply,one,two] using three
  · intro j positive before hit
    have indices : j = 1 ∨ j = 2 := by omega
    rcases indices with rfl | rfl
    · obtain ⟨d,same⟩ := hit
      have retained : (InducedSphericalRotation.dartEmbedding G keep d).snd ∈ keep := d.snd.property
      rw [same] at retained
      exact first_deleted (by simpa only [pow_one,one] using retained)
    · obtain ⟨d,same⟩ := hit
      have retained : (InducedSphericalRotation.dartEmbedding G keep d).snd ∈ keep := d.snd.property
      rw [same] at retained
      exact second_deleted (by
        simpa only [pow_succ',pow_zero,Perm.mul_apply,Perm.one_apply,one,two] using retained)

theorem next_one (a b : (G.induce (keep : Set V)).Dart)
    (step : rotation.vertexRotation (InducedSphericalRotation.dartEmbedding G keep a) =
      InducedSphericalRotation.dartEmbedding G keep b) :
    (InducedSphericalRotation.data G rotation keep outer).vertexRotation a = b := by
  apply next_of_arc G rotation keep outer a b (n := 1)
  exact ⟨by decide,by simpa only [pow_one] using step,by intro j pos before; omega⟩

end
end FourColor.InducedRotationReturn
