import MettapediaFourColor.EulerianDartGeometry

/-!
# Triangular faces have three distinct actual vertices

Looplessness and the literal three-step facial return imply injectivity
of the vertex map on each face. This supplies the geometric triangle used
by face insertions, independently of any colouring or chosen labels.
-/

namespace FourColor.TriangularFaceVertices

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24HexFaceRungType

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : EulerianSphere.Geometry R)

theorem source_step_ne (d : R.D) : R.vertOf (R.phi d) ≠ R.vertOf d := by
  change R.vertOf (R.rho (R.alpha d)) ≠ R.vertOf d
  rw [R.vert_rho]
  exact (R.no_self_loops d).symm

include geometry

theorem source_two_ne (d : R.D) : R.vertOf (R.phi (R.phi d)) ≠ R.vertOf d := by
  have other := source_step_ne R (R.phi (R.phi d))
  rw [EulerianDartGeometry.triangular R geometry d] at other
  exact other.symm

theorem source_injective {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (vertex : R.vertOf a = R.vertOf b) : a = b := by
  have member : b ∈ R.faceOrbit a := by
    have cycle : R.phi.SameCycle a b := Quotient.exact face
    simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and] using cycle
  obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R a).exists_pow_eq
    (R.mem_faceOrbit_self a) member
  have count := geometry.triangles (dartOrbitFace R a)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at bound
  interval_cases k
  · simpa using value
  · have eq : R.phi a = b := by simpa using value
    exact False.elim (source_step_ne R a ((congrArg R.vertOf eq).trans vertex.symm))
  · have eq : R.phi (R.phi a) = b := by simpa [pow_two] using value
    exact False.elim (source_two_ne R geometry a ((congrArg R.vertOf eq).trans vertex.symm))

theorem target_injective {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (vertex : R.vertOf (R.alpha a) = R.vertOf (R.alpha b)) : a = b := by
  apply R.phi.injective
  apply source_injective R geometry
  · simpa only [dartOrbitFace_phi_eq] using face
  · change R.vertOf (R.rho (R.alpha a)) = R.vertOf (R.rho (R.alpha b))
    simpa only [R.vert_rho] using vertex

theorem source_adjacent {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (different : R.vertOf a ≠ R.vertOf b) :
    GoertzelV24FaceDualConnectedness.rotationPrimalGraph R |>.Adj
      (R.vertOf a) (R.vertOf b) := by
  have member : b ∈ R.faceOrbit a := by
    have cycle : R.phi.SameCycle a b := Quotient.exact face
    simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and] using cycle
  obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R a).exists_pow_eq
    (R.mem_faceOrbit_self a) member
  have count := geometry.triangles (dartOrbitFace R a)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at bound
  interval_cases k
  · have eq : a = b := by simpa using value
    exact False.elim (different (congrArg R.vertOf eq))
  · have eq : R.phi a = b := by simpa using value
    exact ⟨a,rfl,by rw [← eq]; exact (R.vert_rho _).symm⟩
  · have eq : R.phi (R.phi a) = b := by simpa [pow_two] using value
    apply SimpleGraph.Adj.symm
    refine ⟨b,rfl,?_⟩
    have back : R.phi b = a := by rw [← eq]; exact EulerianDartGeometry.triangular R geometry a
    rw [← back]
    exact (R.vert_rho _).symm

theorem target_adjacent {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (different : R.vertOf (R.alpha a) ≠ R.vertOf (R.alpha b)) :
    GoertzelV24FaceDualConnectedness.rotationPrimalGraph R |>.Adj
      (R.vertOf (R.alpha a)) (R.vertOf (R.alpha b)) := by
  have first : R.vertOf (R.phi a) = R.vertOf (R.alpha a) := R.vert_rho _
  have second : R.vertOf (R.phi b) = R.vertOf (R.alpha b) := R.vert_rho _
  rw [← first,← second]
  exact source_adjacent R geometry (by simpa only [dartOrbitFace_phi_eq] using face)
    (by simpa only [first,second] using different)

theorem vertex_count : 3 ≤ Fintype.card V := by
  let d := R.outer
  have one := source_step_ne R d
  have two := source_two_ne R geometry d
  have next := source_step_ne R (R.phi d)
  have count : ({R.vertOf d,R.vertOf (R.phi d),R.vertOf (R.phi (R.phi d))} : Finset V).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨one.symm,two.symm,next.symm⟩
  rw [← count]
  exact Finset.card_le_univ _

end
end FourColor.TriangularFaceVertices
