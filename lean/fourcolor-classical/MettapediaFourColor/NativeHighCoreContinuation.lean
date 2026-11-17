import MettapediaFourColor.NativeTwoNormalization
import MettapediaFourColor.NativeTwelveOddReduction

/-!
# The supplied high-core move closes back into the continuation domain

Paid deletion is followed by terminating two-star cleanup. Joint deletion
already has minimum three. Both branches either independently colour the
source or supply a strictly smaller minimum-three native map in the same
curvature domain, with one complete reconstruction and actual dart ancestry.
The no-four and high-core hypotheses remain explicit.
-/
namespace FourColor.NativeHighCoreContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
open NativeTwoNormalization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E)

def prepend_three (d : R.D) (geometry : Geometry R) (three : degree R (R.vertOf d) = 3)
    (next : Form (NativeThreeStar.reduced R d geometry three)) : Form R where
  Vertex := next.Vertex
  Edge := next.Edge
  map := next.map
  core := next.core
  geometry := next.geometry
  minimum := next.minimum
  upper := next.upper
  remote := next.remote
  odd := next.odd
  low := next.low
  vertexMap := fun x => (next.vertexMap x).val
  vertexInjective := Subtype.val_injective.comp next.vertexInjective
  projection := fun x => (next.projection x).val
  injective := Subtype.val_injective.comp next.injective
  edge_preserved := fun x => congrArg Subtype.val (next.edge_preserved x)
  source_preserved := fun x => congrArg Subtype.val (next.source_preserved x)
  steps := next.steps + 1
  dart_count := by
    have first := NativeThreeStar.dart_count R d geometry three
    have rest := next.dart_count
    omega
  reconstruct := by
    intro colour
    obtain ⟨middle,restoreRest⟩ := next.reconstruct colour
    obtain ⟨full,restoreFirst⟩ := NativeThreeStar.reconstruct R d geometry three middle
    exact ⟨full,fun x => (restoreFirst (next.vertexMap x)).trans (restoreRest x)⟩

theorem paid_normalized (core : V) (geometry : Geometry R)
    (paid : NativeTwelveOddReduction.Paid R core geometry) :
    (rotationPrimalGraph R).Colorable 4 ∨ ∃ F : Form R, 0 < F.steps := by
  obtain ⟨d,three,_,result⟩ := paid
  dsimp only at result
  obtain ⟨sphere,_,_,upper,remote,_,_,odd,low,restore⟩ := result
  let S := NativeThreeStar.reduced R d geometry three
  let C := NativeThreeStar.project R d geometry three core
  rcases NativeTwoNormalization.normalize S C sphere upper remote
      (odd.trans (by decide)) low with
    solved | normalized
  · obtain ⟨full,_⟩ := restore solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨next⟩ := normalized
    exact Or.inr ⟨prepend_three R d geometry three next,by simp [prepend_three]⟩

theorem joint_normalized (core : V) (geometry : Geometry R)
    (joint : NativeTwelveOddReduction.Joint R core geometry) :
    ∃ F : Form R, 0 < F.steps := by
  obtain ⟨a,b,first,second,different,common,apart,_,result⟩ := joint
  dsimp only at result
  obtain ⟨sphere,_,minimum,upper,remote,_,_,odd,low,_⟩ := result
  let S := NativeThreeStar.reduced R a geometry first
  let d := NativeTwoEarDeletion.secondDart R a b geometry first different common
  let g := NativeThreeStar.sphere_reduced R a geometry first
  let three := NativeTwoEarDeletion.second_degree R a b geometry first second different common apart
  let T := NativeTwoEarDeletion.reduced R a b geometry first second different common apart
  let K := NativeTwoEarDeletion.core R a b geometry first second different common apart
  let tail := NativeTwoNormalization.identity T K sphere minimum upper remote odd
    (by obtain ⟨x,edge,four⟩ := low; exact ⟨x,edge,le_of_eq four⟩)
  let middle := prepend_three S d g three tail
  exact ⟨prepend_three R a geometry first middle,by simp [prepend_three]⟩

theorem supplied (core : V) (geometry : Geometry R)
    (minimum : ∀ x, 3 ≤ degree R x)
    (upper : ∀ x, x ≠ core → degree R x ≤ 6)
    (noFour : ∀ x, x ≠ core → degree R x ≠ 4)
    (remote : ∀ x, x ≠ core → ¬ (rotationPrimalGraph R).Adj core x → 5 ≤ degree R x)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (high : 19 ≤ degree R core) :
    (rotationPrimalGraph R).Colorable 4 ∨ ∃ F : Form R, 0 < F.steps := by
  rcases NativeTwelveOddReduction.supplied R core geometry minimum upper noFour remote odd high with
    paid | joint
  · exact paid_normalized R core geometry paid
  · exact Or.inr (joint_normalized R core geometry joint)

end
end FourColor.NativeHighCoreContinuation
