import MettapediaFourColor.TriangularFaceVertices
import MettapediaFourColor.EulerianSimpleColouring

/-!
# Distinct triangular faces share at most one actual edge

This is a source-geometry statement. Opposite orientations of two
consecutive edges would give a two-period vertex rotation, contradicting
minimum degree three. No three-connectivity or colouring is assumed.
-/
namespace FourColor.TriangularFaceSeparation

open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24HexFaceRungType

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

include sphere in
theorem two_sided : OrbitFacesTwoSided R := by
  intro d same
  change dartOrbitFace R d = dartOrbitFace R d.symm at same
  have geometry := EulerianSphere.ofSimple rotation sphere
  have first : ((R).phi d).fst = d.snd := (R).vert_rho _
  have equal : (R).phi d = d.symm :=
    TriangularFaceVertices.source_injective R geometry
      (by simpa only [dartOrbitFace_phi_eq] using same) first
  have bad := TriangularFaceVertices.source_two_ne R geometry d
  apply bad
  change ((R).phi ((R).phi d)).fst = d.fst
  rw [equal]
  exact (R).vert_rho _

theorem opposite_face {d : G.Dart} {f : OrbitFace R}
    (member : (R).edgeOf d ∈ orbitFaceBoundary R f)
    (different : f ≠ dartOrbitFace R d) : dartOrbitFace R d.symm = f := by
  obtain ⟨e,inside,edge⟩ := (mem_orbitFaceBoundary_iff R f _).mp member
  have face := (mem_orbitFaceDarts_iff R f e).mp inside
  rcases (R).edge_fiber_two_cases rfl edge with same | reverse
  · exact False.elim (different (by simpa only [same] using face.symm))
  · have result : dartOrbitFace R ((R).alpha d) = f := by
      rw [← reverse]
      exact face
    exact result

include sphere in
theorem no_opposite_consecutive (low : ∀ v, 3 ≤ G.degree v)
    (a b : G.Dart) (step : b = (R).phi a)
    (same : dartOrbitFace R a.symm = dartOrbitFace R b.symm) : False := by
  have geometry := EulerianSphere.ofSimple rotation sphere
  have starts : b.fst = a.snd := step ▸ (R).vert_rho _
  have back : (R).phi b.symm = a.symm :=
    TriangularFaceVertices.source_injective R geometry
      (by simpa only [dartOrbitFace_phi_eq] using same.symm)
      (show ((R).phi b.symm).fst = a.snd from ((R).vert_rho _).trans starts)
  have period : ((R).rho ^ 2) b = b := by
    change (R).rho ((R).rho b) = b
    change rotation.vertexRotation (rotation.vertexRotation b) = b
    change rotation.vertexRotation b = a.symm at back
    rw [back]
    exact step.symm
  have member : b ∈ (R).dartsAt b.fst := by simp [RotationSystem.dartsAt]
  have divides := ((EulerianDartGeometry.vertex_cycle R geometry b.fst).pow_apply_eq member).mp
    period
  have positive : 0 < 2 := by decide
  have bound := Nat.le_of_dvd positive divides
  change EulerianSphere.degree R b.fst ≤ 2 at bound
  rw [EulerianSimpleColouring.degree] at bound
  have := low b.fst
  omega

include sphere in
theorem shared_edge_unique (low : ∀ v, 3 ≤ G.degree v)
    (f g : OrbitFace R) (different : f ≠ g) (e a : G.edgeSet)
    (ef : e ∈ orbitFaceBoundary R f) (eg : e ∈ orbitFaceBoundary R g)
    (af : a ∈ orbitFaceBoundary R f) (ag : a ∈ orbitFaceBoundary R g) : e = a := by
  obtain ⟨d,insideD,edgeD⟩ := (mem_orbitFaceBoundary_iff R f e).mp ef
  obtain ⟨b,insideB,edgeB⟩ := (mem_orbitFaceBoundary_iff R f a).mp af
  have faceD := (mem_orbitFaceDarts_iff R f d).mp insideD
  have faceB := (mem_orbitFaceDarts_iff R f b).mp insideB
  have oppositeD : dartOrbitFace R d.symm = g :=
    opposite_face rotation (edgeD.symm ▸ eg)
      (fun equal => different (faceD.symm.trans equal.symm))
  have oppositeB : dartOrbitFace R b.symm = g :=
    opposite_face rotation (edgeB.symm ▸ ag)
      (fun equal => different (faceB.symm.trans equal.symm))
  have member : b ∈ (R).faceOrbit d := by
    have same : ((R).phi).SameCycle d b := Quotient.exact (faceD.trans faceB.symm)
    simpa only [RotationSystem.faceOrbit,Finset.mem_filter,Finset.mem_univ,true_and] using same
  obtain ⟨k,bound,value⟩ := (faceOrbit_isCycleOn R d).exists_pow_eq
    ((R).mem_faceOrbit_self d) member
  have count := sphere.triangles (dartOrbitFace R d)
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at count
  rw [count] at bound
  interval_cases k
  · have equal : d = b := by simpa using value
    exact edgeD.symm.trans ((congrArg (R).edgeOf equal).trans edgeB)
  · have step : b = (R).phi d := by simpa using value.symm
    exact (no_opposite_consecutive rotation sphere low d b step
      (oppositeD.trans oppositeB.symm)).elim
  · have step : d = (R).phi b := by
      have equal : (R).phi ((R).phi d) = b := by simpa [pow_two] using value
      rw [← equal]
      exact (EulerianDartGeometry.triangular R (EulerianSphere.ofSimple rotation sphere) d).symm
    exact (no_opposite_consecutive rotation sphere low b d step
      (oppositeB.trans oppositeD.symm)).elim

end
end FourColor.TriangularFaceSeparation
