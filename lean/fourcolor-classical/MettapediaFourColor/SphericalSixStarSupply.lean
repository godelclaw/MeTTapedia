import MettapediaFourColor.SixStarCounting
import Mettapedia.GraphTheory.FourColor.SimpleGraphRotationSystem
import Mettapedia.GraphTheory.FourColor.PlanePatchCurvature

/-!
# Euler curvature supplies an all-six star above seventy-two vertices

A spherical triangulation is represented by its actual simple-graph
darts, cyclic vertex rotations, triangular facial orbits and sphere Euler
identity. Euler and the dart partitions derive twelve degree-five vertices;
the defect-neighbourhood argument then supplies the complete six-star.
No reducibility or Four Colour theorem is used in this supply argument.
-/

namespace FourColor.SphericalSixStarSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

/-- The usual connected cellular sphere with triangular faces, stated on
the complete darts and edges of the given simple graph. -/
structure Sphere (rotation : Data G) : Prop where
  connected : G.Connected
  cyclic : rotation.IsVertexwiseCyclic
  euler : (Fintype.card V : ℤ) - Fintype.card G.edgeSet +
    Fintype.card (OrbitFace rotation.toRotationSystem) = 2
  triangles : ∀ f : OrbitFace rotation.toRotationSystem,
    (orbitFaceDarts rotation.toRotationSystem f).card = 3

theorem curvature (rotation : Data G) (sphere : Sphere G rotation) :
    (∑ v : V, (6 - (G.degree v : ℤ))) = 12 := by
  let R := rotation.toRotationSystem
  have edge_count := R.card_darts_eq_twice_card_edges
  have face_count := sum_card_orbitFaceDarts_eq_card_darts R
  have triangle_count : Fintype.card G.Dart =
      3 * Fintype.card (OrbitFace R) := by
    calc
      _ = ∑ f : OrbitFace R, (orbitFaceDarts R f).card := face_count.symm
      _ = ∑ _f : OrbitFace R, 3 :=
        Finset.sum_congr rfl (fun f _ => sphere.triangles f)
      _ = _ := by simp [Nat.mul_comm]
  have degrees_sum := G.dart_card_eq_sum_degrees
  have degrees_sum' : (∑ v : V, G.degree v) = Fintype.card G.Dart := by
    convert degrees_sum.symm using 1
    exact Finset.sum_congr rfl (fun v _ => G.degree_instance_independent v _ _)
  have edge_int : (Fintype.card G.Dart : ℤ) = 2 * Fintype.card G.edgeSet := by
    exact_mod_cast edge_count
  have face_int : (Fintype.card G.Dart : ℤ) = 3 * Fintype.card (OrbitFace R) := by
    exact_mod_cast triangle_count
  have degree_int : (∑ v : V, (G.degree v : ℤ)) = Fintype.card G.Dart := by
    exact_mod_cast degrees_sum'
  rw [Finset.sum_sub_distrib, degree_int]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [sphere.euler]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- This arithmetic step is shared by a triangulation and its exact
cubic-dual presentation. Its curvature input is derived from Euler at
both consumers. -/
theorem defects_twelve_of_curvature
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (balance : (∑ v : V, (6 - (G.degree v : ℤ))) = 12) :
    (SixStarCounting.defects G).card = 12 := by
  classical
  have terms (v : V) : (6 - (G.degree v : ℤ)) =
      if G.degree v ≠ 6 then (1 : ℤ) else 0 := by
    rcases degrees v with five | six
    · simp [five]
    · simp [six]
  have eq : (∑ v : V, (6 - (G.degree v : ℤ))) =
      ((SixStarCounting.defects G).card : ℤ) := by
    calc
      _ = ∑ v : V, if G.degree v ≠ 6 then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl (fun v _ => terms v)
      _ = _ := by
        simpa only [SixStarCounting.defects] using
          (Finset.sum_boole (R := ℤ) (fun v : V => G.degree v ≠ 6) Finset.univ)
  exact_mod_cast eq.symm.trans balance

theorem defects_twelve (rotation : Data G) (sphere : Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    (SixStarCounting.defects G).card = 12 :=
  defects_twelve_of_curvature G degrees (curvature G rotation sphere)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem supply_of_twelve
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (twelve : (SixStarCounting.defects G).card = 12)
    (large : 72 < Fintype.card V) : SixStarCounting.AllSixStar G := by
  classical
  apply SixStarCounting.exists_of_budget_lt G
  rw [SixStarCounting.budget_of_five_six G degrees, twelve]
  exact large

/-- Every such spherical triangulation is small or supplies the actual
degree-six centre and all six degree-six neighbours. -/
theorem small_or_star (rotation : Data G) (sphere : Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    Fintype.card V ≤ 72 ∨ SixStarCounting.AllSixStar G := by
  by_cases small : Fintype.card V ≤ 72
  · exact Or.inl small
  · exact Or.inr (supply_of_twelve G degrees
      (defects_twelve G rotation sphere degrees) (by omega))

end
end FourColor.SphericalSixStarSupply
