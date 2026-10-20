import MettapediaFourColor.SphericalSixStarSupply
import MettapediaFourColor.ExceptionalOverlap

/-!
# Spherical count interfaces for actual triangular rotations

In a simple graph, a triangular facial return cannot have period one or
two. Its actual orbit therefore consists of three distinct darts. These
orbits partition the full dart set. Together with the two-darts-per-edge
identity, the usual Euler dart count supplies the spherical interface.
This avoids evaluating a quotient face census for a concrete embedding.
-/

namespace FourColor.TriangularRotationSphere

open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ExceptionalOverlap

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (R : SimpleGraphDartRotation.Data G) (tri : Triangular R)

include tri in
theorem triangles (face : OrbitFace R.toRotationSystem) :
    (orbitFaceDarts R.toRotationSystem face).card = 3 := by
  classical
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq R.toRotationSystem face
  let f := R.toRotationSystem.phi
  have first (e : G.Dart) : (f e).fst = e.snd := R.vertexRotation_fst e.symm
  have no_fixed (e : G.Dart) : f e ≠ e := by
    intro equal
    exact e.adj.ne ((congrArg (fun x : G.Dart => x.fst) equal).symm.trans (first e))
  have returns (e : G.Dart) : f (f (f e)) = e := tri e
  have cube : f ^ 3 = 1 := by
    ext e
    simpa [pow_succ] using returns e
  have short : orderOf f ≤ 3 := Nat.le_of_dvd (by omega)
    (orderOf_dvd_of_pow_eq_one cube)
  have all : orbitFaceDarts R.toRotationSystem (dartOrbitFace R.toRotationSystem d) =
      {d, f d, f (f d)} := by
    ext e
    constructor
    · intro member
      have orbit : f.SameCycle d e :=
        (Quotient.exact ((mem_orbitFaceDarts_iff _ _ _).mp member)).symm
      obtain ⟨k, bound, value⟩ := orbit.exists_pow_eq'
      have small : k < 3 := bound.trans_le short
      interval_cases k
      · have same : d = e := by simpa using value
        simp only [same, Finset.mem_insert_self]
      · have same : f d = e := by simpa using value
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl same.symm))
      · have same : f (f d) = e := by simpa [pow_two] using value
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr same.symm))
    · intro member
      rcases Finset.mem_insert.mp member with rfl | member
      · exact (mem_orbitFaceDarts_iff _ _ _).mpr rfl
      · rcases Finset.mem_insert.mp member with rfl | member
        · exact (mem_orbitFaceDarts_iff _ _ _).mpr (dartOrbitFace_phi_eq _ _)
        · have same := Finset.mem_singleton.mp member
          subst e
          exact (mem_orbitFaceDarts_iff _ _ _).mpr
            ((dartOrbitFace_phi_eq _ _).trans (dartOrbitFace_phi_eq _ _))
  have different01 : d ≠ f d := (no_fixed d).symm
  have different02 : d ≠ f (f d) := by
    intro same
    exact no_fixed d ((congrArg f same).trans (returns d))
  have different12 : f d ≠ f (f d) := (no_fixed (f d)).symm
  rw [all]
  simp [different01, different02, different12]

include tri in
theorem dart_count : Fintype.card G.Dart = 3 * Fintype.card (OrbitFace R.toRotationSystem) := by
  have partition := sum_card_orbitFaceDarts_eq_card_darts R.toRotationSystem
  calc
    _ = ∑ face : OrbitFace R.toRotationSystem, (orbitFaceDarts R.toRotationSystem face).card :=
      partition.symm
    _ = ∑ _face : OrbitFace R.toRotationSystem, 3 :=
      Finset.sum_congr rfl (fun face _ => triangles R tri face)
    _ = _ := by simp [Nat.mul_comm]

include tri in
theorem of_dart_count (connected : G.Connected) (cyclic : R.IsVertexwiseCyclic)
    (balance : Fintype.card G.Dart + 12 = 6 * Fintype.card V) :
    SphericalSixStarSupply.Sphere G R := by
  have edges := G.dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at edges
  have faces := dart_count R tri
  refine ⟨connected, cyclic, ?_, triangles R tri⟩
  have edges_int : (Fintype.card G.Dart : ℤ) = 2 * Fintype.card G.edgeSet := by
    exact_mod_cast edges
  have faces_int : (Fintype.card G.Dart : ℤ) =
      3 * Fintype.card (OrbitFace R.toRotationSystem) := by exact_mod_cast faces
  have balance_int : (Fintype.card G.Dart : ℤ) + 12 = 6 * Fintype.card V := by
    exact_mod_cast balance
  omega

variable [G.LocallyFinite]

include tri in
theorem of_curvature (connected : G.Connected) (cyclic : R.IsVertexwiseCyclic)
    (curvature : (∑ v : V, (6 - (G.degree v : ℤ))) = 12) :
    SphericalSixStarSupply.Sphere G R := by
  apply of_dart_count R tri connected cyclic
  have sum_nat : (∑ v : V, G.degree v) = Fintype.card G.Dart := by
    convert G.dart_card_eq_sum_degrees.symm using 1
    exact Finset.sum_congr rfl (fun v _ => G.degree_instance_independent v _ _)
  have sum_int : (∑ v : V, (G.degree v : ℤ)) = Fintype.card G.Dart := by
    exact_mod_cast sum_nat
  rw [Finset.sum_sub_distrib, sum_int] at curvature
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at curvature
  omega

end
end FourColor.TriangularRotationSphere
