import MettapediaFourColor.EulerianSphere
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarDualStructure
import Mettapedia.GraphTheory.Hypermap.Connectivity
import Mettapedia.GraphTheory.Hypermap.Euler

/-!
# Vertex cycles supplied by connected dart geometry and Euler equality

A displayed vertex may initially have more than one rotation orbit. A
connected dart system with spherical Euler equality cannot have such a
split: its actual vertex-orbit count is at least the displayed count,
and the permutation Euler bound gives the opposite inequality.
-/
namespace FourColor.NativeVertexCycleSupply
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24PermutationOrbitSurgery GoertzelV24StellarDualStructure
open GoertzelV24StellarRotationSystem GoertzelV24WordReachability

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def vertexOfOrbit : Quotient (SameCycle.setoid R.rho) → V :=
  Quotient.lift R.vertOf (fun _ _ same => vertOf_eq_of_rho_sameCycle R same)

theorem reading_surjective (covered : Function.Surjective R.vertOf) :
    Function.Surjective (vertexOfOrbit R) := by
  intro v
  obtain ⟨d,rfl⟩ := covered v
  exact ⟨Quotient.mk _ d,rfl⟩

theorem cyclic (covered : Function.Surjective R.vertOf)
    (connected : Mettapedia.GraphTheory.Hypermap.compCount
      (Mettapedia.GraphTheory.Hypermap.ofRotationSystem R) = 1)
    (euler : (Fintype.card V : ℤ) - Fintype.card E +
      Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace R) = 2) :
    GoertzelV24FaceDualConnectedness.VertexRotationCyclic R := by
  have bound := Mettapedia.GraphTheory.Hypermap.eulerLhs_le_eulerRhs
    (Mettapedia.GraphTheory.Hypermap.ofRotationSystem R)
  rw [Mettapedia.GraphTheory.Hypermap.eulerLhs_eq_orbit_sum,
    Mettapedia.GraphTheory.Hypermap.eulerRhs_eq_card_add_two_mul_compCount,
    Mettapedia.GraphTheory.Hypermap.ofRotationSystem_edge,
    Mettapedia.GraphTheory.Hypermap.orbitCount_node,
    Mettapedia.GraphTheory.Hypermap.ofRotationSystem_face,
    connected,orbitCount_alpha_eq_card_edge R,
    orbitCount_phi_eq_card_orbitFace R] at bound
  have darts := R.card_darts_eq_twice_card_edges
  have lower := Fintype.card_le_of_surjective _ (reading_surjective R covered)
  have count : Fintype.card (Quotient (SameCycle.setoid R.rho)) = Fintype.card V := by
    change Fintype.card V ≤ orbitCount R.rho at lower
    change orbitCount R.rho = Fintype.card V
    omega
  have faithful := (Fintype.bijective_iff_surjective_and_card (vertexOfOrbit R)).mpr
    ⟨reading_surjective R covered,count⟩
  intro d e same
  have sameOrbit : Quotient.mk (SameCycle.setoid R.rho) d =
      Quotient.mk (SameCycle.setoid R.rho) e := faithful.1 same
  exact @Quotient.exact R.D (SameCycle.setoid R.rho) d e sameOrbit

theorem primal_connected (covered : Function.Surjective R.vertOf)
    (count : Mettapedia.GraphTheory.Hypermap.compCount
      (Mettapedia.GraphTheory.Hypermap.ofRotationSystem R) = 1) :
    (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Connected := by
  have words : wordOrbitCount [R.rho,R.alpha] = 1 :=
    (Mettapedia.GraphTheory.Hypermap.compCount_ofRotationSystem R).symm.trans count
  obtain ⟨one,unique⟩ := Fintype.card_eq_one_iff.mp words
  have all (a b : R.D) : WordReachable [R.rho,R.alpha] a b := by
    have same : Quotient.mk (wordSetoid [R.rho,R.alpha]) a =
        Quotient.mk (wordSetoid [R.rho,R.alpha]) b :=
      (unique _).trans (unique _).symm
    exact @Quotient.exact R.D (wordSetoid [R.rho,R.alpha]) a b same
  have readPath {a b : R.D} (path : WordReachable [R.rho,R.alpha] a b) :
      (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Reachable
        (R.vertOf a) (R.vertOf b) := by
    induction path with
    | refl => exact .refl _
    | @tail u v prior edge ih =>
      obtain ⟨g,member,rfl⟩ := edge
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · simpa only [R.vert_rho] using ih
      · exact ih.trans (show (GoertzelV24FaceDualConnectedness.rotationPrimalGraph R).Adj
          (R.vertOf u) (R.vertOf (R.alpha u)) from ⟨u,rfl,rfl⟩).reachable
  letI : Nonempty V := ⟨R.vertOf R.outer⟩
  refine ⟨fun v w => ?_⟩
  obtain ⟨a,rfl⟩ := covered v
  obtain ⟨b,rfl⟩ := covered w
  exact readPath (all a b)

end
end FourColor.NativeVertexCycleSupply
