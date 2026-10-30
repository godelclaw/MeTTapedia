import MettapediaFourColor.TriangularFaceVertices
import MettapediaFourColor.SimpleSphericalBacking

/-!
# Simultaneous tetrahedral insertions in actual triangular faces

The existing stellar dart constructor inserts one vertex into every face.
For a simple spherical triangulation its new edges have distinct endpoint
pairs: a triangular face meets each vertex only once. Thus the simultaneous
construction is again a simple spherical triangulation, including when
the selected triangles share old vertices or edges.
-/

namespace FourColor.SphericalStellation

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarRotationSystem GoertzelV24StellarSubdivision
open GoertzelV24StellarDualStructure GoertzelV24SphericalGraphPresentation
open GoertzelV24RotationSystemPrimalGraphBacking

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

section Literal

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : EulerianSphere.Geometry R)

include geometry in
theorem ordered_injective
    (simple : Function.Injective (fun d : R.D => (R.vertOf d,R.vertOf (R.alpha d)))) :
    Function.Injective (fun d : (rotationSystem R).D =>
      ((rotationSystem R).vertOf d,(rotationSystem R).vertOf ((rotationSystem R).alpha d))) := by
  intro a b same
  have first := congrArg Prod.fst same
  have second := congrArg Prod.snd same
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [rotationSystem_vertOf,rotationSystem_alpha,stellarFlip_old,
      stellarFlip_apex,stellarFlip_rim,stellarVertOf_old,stellarVertOf_apex,
      stellarVertOf_rim,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at first second
  · exact congrArg Sum.inl (simple (Prod.ext first second))
  · exact congrArg (fun d => Sum.inr (Sum.inl d))
      (TriangularFaceVertices.target_injective R geometry second first)
  · exact congrArg (fun d => Sum.inr (Sum.inr d))
      (TriangularFaceVertices.target_injective R geometry first second)

end Literal

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

def native := rotationSystem rotation.toRotationSystem

def graph : SimpleGraph (StellarVertex rotation.toRotationSystem) :=
  rotationPrimalGraph (native G rotation)

theorem geometry (sphere : SphericalSixStarSupply.Sphere G rotation) :
    EulerianSphere.Geometry (native G rotation) := by
  let original := EulerianSphere.ofSimple rotation sphere
  let presentation : ConnectedSphericalGraphPresentation G :=
    ⟨rotation,sphere.connected,original.cyclic,sphere.euler⟩
  have size := TriangularFaceVertices.vertex_count rotation.toRotationSystem original
  exact ⟨stellar_primalConnected presentation size,
    stellar_vertexRotationCyclic rotation.toRotationSystem original.cyclic,
    stellar_euler_semantic presentation size,
    orbitFaceDarts_card_three rotation.toRotationSystem⟩

theorem simple (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Function.Injective (native G rotation).endpoints := by
  apply SimpleSphericalBacking.endpoint_injective
  apply ordered_injective rotation.toRotationSystem (EulerianSphere.ofSimple rotation sphere)
  intro a b same
  exact SimpleGraph.Dart.ext a b same

def data (sphere : SphericalSixStarSupply.Sphere G rotation) :
    SimpleGraphDartRotation.Data (graph G rotation) :=
  graphData (native G rotation) (simple G rotation sphere)

theorem sphere (original : SphericalSixStarSupply.Sphere G rotation) :
    SphericalSixStarSupply.Sphere (graph G rotation) (data G rotation original) :=
  SimpleSphericalBacking.sphere _ (geometry G rotation original) (simple G rotation original)

end
end FourColor.SphericalStellation
