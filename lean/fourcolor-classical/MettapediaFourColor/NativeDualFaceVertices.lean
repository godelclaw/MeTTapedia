import MettapediaFourColor.NativeTriangularDual

/-!
# Actual cubic-dual faces are the original simple-sphere vertices

The equivalence preserves every representative dart and reads facial
length as the original degree. Opposite faces across a dart retain
their original adjacency. Distinct darts on the same face have distinct
opposite source vertices, because the original graph is simple.
-/
namespace FourColor.NativeDualFaceVertices

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationSystemPrimalGeometryTransport
open GoertzelV24RotationSystemPrimalFaceTransport NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 3 ≤ G.degree v)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "D" => data rotation sphere low
local notation "S" => Data.toRotationSystem (graph rotation sphere) (data rotation sphere low)
local notation "P" => primalDartEquiv (N) (simple rotation sphere low)

def nativeLabel : OrbitFace (N) → V := Quotient.lift (fun d : G.Dart => d.fst) (by
  intro d e same
  change ((N).phi).SameCycle d e at same
  rw [face_step] at same
  exact GoertzelV24StellarRotationSystem.vertOf_eq_of_rho_sameCycle R same)

def nativeFaces : OrbitFace (N) ≃ V := Equiv.ofBijective (nativeLabel rotation sphere) (by
  constructor
  · intro a b same
    induction a using Quotient.inductionOn with | h d =>
      induction b using Quotient.inductionOn with | h e =>
        apply Quotient.sound
        change ((N).phi).SameCycle d e
        rw [face_step]
        exact (EulerianSphere.ofSimple rotation sphere).cyclic d e same
  · intro v
    obtain ⟨d,source⟩ := EulerianSphere.vertex_surjective R
      (EulerianSphere.ofSimple rotation sphere) v
    exact ⟨dartOrbitFace (N) d,source⟩)

def faces : OrbitFace (S) ≃ V :=
  (graphFaceEquiv (N) (simple rotation sphere low)).symm.trans (nativeFaces rotation sphere)

theorem value (d : (S).D) : faces rotation sphere low (dartOrbitFace (S) d) = ((P).symm d).fst := by
  obtain ⟨a,rfl⟩ := (P).surjective d
  change nativeLabel rotation sphere
    ((graphFaceEquiv (N) (simple rotation sphere low)).symm
      (dartOrbitFace (graphData (N) (simple rotation sphere low)).toRotationSystem
        (P a))) = ((P).symm (P a)).fst
  rw [← graphFaceEquiv_dartOrbitFace,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem opposite_value (d : (S).D) :
    faces rotation sphere low (dartOrbitFace (S) ((S).alpha d)) = ((P).symm d).snd := by
  obtain ⟨a,rfl⟩ := (P).surjective d
  change faces rotation sphere low (dartOrbitFace (S) (P a).symm) =
    ((P).symm (P a)).snd
  rw [← primalDartEquiv_alpha,value,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem adjacent (d : (S).D) :
    G.Adj (faces rotation sphere low (dartOrbitFace (S) d))
      (faces rotation sphere low (dartOrbitFace (S) ((S).alpha d))) := by
  rw [value,opposite_value]
  exact ((P).symm d).adj

theorem length (f : OrbitFace (S)) : (orbitFaceDarts (S) f).card =
    G.degree (faces rotation sphere low f) := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (S) f
  obtain ⟨a,rfl⟩ := (P).surjective d
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,NativeTriangularDual.graph_face_period,
    value,Equiv.symm_apply_apply]

theorem opposite_injective (f : OrbitFace (S)) :
    Set.InjOn (fun d => faces rotation sphere low (dartOrbitFace (S) ((S).alpha d)))
      {d | dartOrbitFace (S) d = f} := by
  intro a ha b hb same
  apply (P).symm.injective
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (value rotation sphere low a).symm.trans
      ((congrArg (faces rotation sphere low) (ha.trans hb.symm)).trans
        (value rotation sphere low b))
  · exact (opposite_value rotation sphere low a).symm.trans
      (same.trans (opposite_value rotation sphere low b))

end
end FourColor.NativeDualFaceVertices
