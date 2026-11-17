import MettapediaFourColor.NativeDualFaceVertices
import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType

/-!
# Original triangular geometry supplies simple dual facial circuits

On one dual face, equality of dual vertices is equality of original
triangular faces at a common source vertex. Their source darts are equal.
Five facial steps therefore give five distinct actual vertices in cyclic
adjacency order, without assuming a new embedded pentagon occurrence.
-/
namespace FourColor.NativeDualFaceCycle

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24HexFaceRungType
open NativeTriangularDual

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
local notation "S" => Data.toRotationSystem (graph rotation sphere) (data rotation sphere low)
local notation "P" => primalDartEquiv (N) (simple rotation sphere low)

theorem vertex_injective (f : OrbitFace (S)) :
    Set.InjOn (S).vertOf {d | dartOrbitFace (S) d = f} := by
  intro a ha b hb same
  change a.fst = b.fst at same
  apply (P).symm.injective
  apply TriangularFaceVertices.source_injective R (EulerianSphere.ofSimple rotation sphere)
  · have face := (primalDartEquiv_symm_fst (N) (simple rotation sphere low) a).trans
      (same.trans (primalDartEquiv_symm_fst (N) (simple rotation sphere low) b).symm)
    exact face
  · exact (NativeDualFaceVertices.value rotation sphere low a).symm.trans
      ((congrArg (NativeDualFaceVertices.faces rotation sphere low) (ha.trans hb.symm)).trans
        (NativeDualFaceVertices.value rotation sphere low b))

def dartAt (d : (S).D) (five : ((S).faceOrbit d).card = 5) (i : Fin 5) : (S).D :=
  faceCycleDart (S) d ⟨i.val,by rw [five]; exact i.isLt⟩

def vertex (d : (S).D) (five : ((S).faceOrbit d).card = 5) (i : Fin 5) :
    OrbitFace R := (S).vertOf (dartAt rotation sphere low d five i)

theorem on_face (d : (S).D) (five : ((S).faceOrbit d).card = 5) (i : Fin 5) :
    dartOrbitFace (S) (dartAt rotation sphere low d five i) = dartOrbitFace (S) d := by
  apply (mem_orbitFaceDarts_iff (S) _ _).mp
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  exact faceCycleDart_mem (S) d _

theorem injective (d : (S).D) (five : ((S).faceOrbit d).card = 5) :
    Function.Injective (vertex rotation sphere low d five) := by
  intro i j same
  have equal := vertex_injective rotation sphere low (dartOrbitFace (S) d)
    (on_face rotation sphere low d five i) (on_face rotation sphere low d five j) same
  have indices := faceCycleDart_injective (S) d equal
  exact Fin.ext (congrArg (fun p : Fin ((S).faceOrbit d).card => p.val) indices)

theorem next (d : (S).D) (five : ((S).faceOrbit d).card = 5) (i : Fin 5) :
    dartAt rotation sphere low d five (i+1) = (S).phi (dartAt rotation sphere low d five i) := by
  have wrap := (faceOrbit_isCycleOn (S) d).pow_card_apply ((S).mem_faceOrbit_self d)
  rw [five] at wrap
  fin_cases i
  all_goals first
    | rfl
    | simpa [dartAt,faceCycleDart,pow_succ',Equiv.Perm.coe_mul,Function.comp_apply] using wrap.symm

theorem adjacent (d : (S).D) (five : ((S).faceOrbit d).card = 5) (i : Fin 5) :
    (graph rotation sphere).Adj (vertex rotation sphere low d five i)
      (vertex rotation sphere low d five (i+1)) := by
  dsimp only [vertex]
  rw [next,(S).vert_phi_eq_vert_alpha]
  exact (dartAt rotation sphere low d five i).adj

end
end FourColor.NativeDualFaceCycle
