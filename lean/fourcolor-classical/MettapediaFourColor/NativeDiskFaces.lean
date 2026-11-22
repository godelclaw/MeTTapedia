import MettapediaFourColor.TriangularDiskDoubleColouring
import MettapediaFourColor.TriangularFaceVertices

/-!
# Every facial boundary of a simple triangular disk is simple

The outer face is simple by the actual disk geometry. For an inner face,
the three-step return and looplessness force three distinct vertices.
These facts supply the literal boundary incidences used by coning, without
assuming that the outer face itself is triangular.
-/
namespace FourColor.NativeDiskFaces

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R)

include disk in
theorem inner_cube (d : R.D) (away : dartOrbitFace R d ≠ outer R) :
    R.phi (R.phi (R.phi d)) = d := by
  have returned := (GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R d).pow_card_apply
    (R.mem_faceOrbit_self d)
  have count := disk.triangles (dartOrbitFace R d) away
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at returned
  simpa only [pow_succ,pow_zero,Perm.mul_apply,Perm.one_apply] using returned

include disk in
theorem source_injective {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (vertex : R.vertOf a = R.vertOf b) : a = b := by
  by_cases atOuter : dartOrbitFace R a = outer R
  · exact congrArg Subtype.val (@disk.outer_simple
      ⟨a,atOuter⟩ ⟨b,face.symm.trans atOuter⟩ vertex)
  · have member : b ∈ R.faceOrbit a := by
      have cycle : R.phi.SameCycle a b := Quotient.exact face
      simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and]
        using cycle
    obtain ⟨k,bound,value⟩ :=
      (GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R a).exists_pow_eq
        (R.mem_faceOrbit_self a) member
    have count := disk.triangles (dartOrbitFace R a) atOuter
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
    rw [count] at bound
    interval_cases k
    · simpa using value
    · have step : R.phi a = b := by simpa using value
      exact (TriangularFaceVertices.source_step_ne R a
        ((congrArg R.vertOf step).trans vertex.symm)).elim
    · have step : R.phi (R.phi a) = b := by simpa [pow_two] using value
      have bad := TriangularFaceVertices.source_step_ne R (R.phi (R.phi a))
      rw [inner_cube R disk a atOuter] at bad
      exact (bad (vertex.trans (congrArg R.vertOf step).symm)).elim

include disk in
theorem target_injective {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (vertex : R.vertOf (R.alpha a) = R.vertOf (R.alpha b)) : a = b := by
  apply R.phi.injective
  apply source_injective R disk
  · simpa only [dartOrbitFace_phi_eq] using face
  · change R.vertOf (R.rho (R.alpha a)) = R.vertOf (R.rho (R.alpha b))
    simpa only [R.vert_rho] using vertex

include disk in
theorem source_adjacent {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (inner : dartOrbitFace R a ≠ outer R)
    (different : R.vertOf a ≠ R.vertOf b) :
    (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) := by
  have member : b ∈ R.faceOrbit a := by
    have cycle : R.phi.SameCycle a b := Quotient.exact face
    simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and] using cycle
  obtain ⟨k,bound,value⟩ :=
    (GoertzelV24HexFaceRungType.faceOrbit_isCycleOn R a).exists_pow_eq
      (R.mem_faceOrbit_self a) member
  have count := disk.triangles (dartOrbitFace R a) inner
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at bound
  interval_cases k
  · have same : a = b := by simpa using value
    exact (different (congrArg R.vertOf same)).elim
  · have step : R.phi a = b := by simpa using value
    exact ⟨a,rfl,by rw [← step]; exact (R.vert_rho _).symm⟩
  · have step : R.phi (R.phi a) = b := by simpa [pow_two] using value
    apply SimpleGraph.Adj.symm
    refine ⟨b,rfl,?_⟩
    have back : R.phi b = a := by rw [← step]; exact inner_cube R disk a inner
    rw [← back]
    exact (R.vert_rho _).symm

include disk in
theorem target_adjacent {a b : R.D}
    (face : dartOrbitFace R a = dartOrbitFace R b)
    (inner : dartOrbitFace R a ≠ outer R)
    (different : R.vertOf (R.alpha a) ≠ R.vertOf (R.alpha b)) :
    (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) (R.vertOf (R.alpha b)) := by
  have first : R.vertOf (R.phi a) = R.vertOf (R.alpha a) := R.vert_rho _
  have second : R.vertOf (R.phi b) = R.vertOf (R.alpha b) := R.vert_rho _
  rw [← first,← second]
  exact source_adjacent R disk (by simpa only [dartOrbitFace_phi_eq] using face)
    (by simpa only [dartOrbitFace_phi_eq] using inner)
    (by simpa only [first,second] using different)

include disk in
theorem vertex_surjective : Function.Surjective R.vertOf := by
  intro v
  have positive : 0 < (R.dartsAt v).card := by
    have lower := disk.minimum v
    change 2 ≤ (R.dartsAt v).card at lower
    omega
  obtain ⟨d,member⟩ := Finset.card_pos.mp positive
  exact ⟨d,(Finset.mem_filter.mp member).2⟩

end
end FourColor.NativeDiskFaces
