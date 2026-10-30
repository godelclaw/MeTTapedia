import MettapediaFourColor.SphericalSixStarSupply
import Mathlib.Tactic

/-!
# Intrinsic supply for Eulerian spherical triangulations

Vertices, edges and facial walks are those of the actual rotation system.
Parallel edges retain separate darts. Euler's identity supplies a vertex
of degree two or four; the degree-four branch is used only after ruling
out degree two. No colouring, construction history or minimal-counterexample
assumption occurs in the geometric domain.

The reduction programme follows the Golovina--Yaglom proof described in
section 2 of Tsai and West, *A new proof of 3-colorability of Eulerian
triangulations*. This module proves supply, not the reduction or colouring
theorem.
-/

namespace FourColor.EulerianSphere

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open scoped BigOperators

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

/-- Degree counts edge occurrences, including parallel edges. -/
def degree (v : V) : ℕ := (R.dartsAt v).card

/-- Connected cellular sphere geometry with triangular facial walks. -/
structure Geometry : Prop where
  connected : (rotationPrimalGraph R).Connected
  cyclic : VertexRotationCyclic R
  euler : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card (OrbitFace R) = 2
  triangles : ∀ f : OrbitFace R, (orbitFaceDarts R f).card = 3

def EvenDegrees : Prop := ∀ v : V, Even (degree R v)

theorem sum_degrees : (∑ v : V, degree R v) = Fintype.card R.D := by
  symm
  change (Finset.univ : Finset R.D).card =
    ∑ v : V, (Finset.univ.filter fun d => R.vertOf d = v).card
  exact Finset.card_eq_sum_card_fiberwise (by simp)

theorem dart_count (geometry : Geometry R) :
    Fintype.card R.D = 3 * Fintype.card (OrbitFace R) := by
  calc
    _ = ∑ f : OrbitFace R, (orbitFaceDarts R f).card :=
      (sum_card_orbitFaceDarts_eq_card_darts R).symm
    _ = ∑ _f : OrbitFace R, 3 :=
      Finset.sum_congr rfl (fun f _ => geometry.triangles f)
    _ = _ := by simp [Nat.mul_comm]

theorem curvature (geometry : Geometry R) :
    (∑ v : V, (6 - (degree R v : ℤ))) = 12 := by
  have edges : (Fintype.card R.D : ℤ) = 2 * Fintype.card E := by
    exact_mod_cast R.card_darts_eq_twice_card_edges
  have faces : (Fintype.card R.D : ℤ) = 3 * Fintype.card (OrbitFace R) := by
    exact_mod_cast dart_count R geometry
  have degrees : (∑ v : V, (degree R v : ℤ)) = Fintype.card R.D := by
    exact_mod_cast sum_degrees R
  rw [Finset.sum_sub_distrib, degrees]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [geometry.euler]

/-- Connectedness and an actual edge exclude unused vertex labels. -/
theorem vertex_surjective (geometry : Geometry R) : Function.Surjective R.vertOf := by
  intro v
  by_cases same : v = R.vertOf R.outer
  · exact ⟨R.outer, same.symm⟩
  · obtain ⟨w, adjacent⟩ :=
      (geometry.connected v (R.vertOf R.outer)).nonempty_neighborSet_left same
    obtain ⟨d, source, _target⟩ := adjacent
    exact ⟨d, source⟩

theorem degree_positive (geometry : Geometry R) (v : V) : 0 < degree R v := by
  obtain ⟨d, source⟩ := vertex_surjective R geometry v
  apply Finset.card_pos.mpr
  exact ⟨d, by simp [RotationSystem.dartsAt, source]⟩

theorem minimum_two (geometry : Geometry R) (even : EvenDegrees R) (v : V) :
    2 ≤ degree R v := by
  obtain ⟨k, hk⟩ := even v
  have positive := degree_positive R geometry v
  omega

/-- Euler supplies an applicable size of star before any repair is chosen. -/
theorem low_degree (geometry : Geometry R) (even : EvenDegrees R) :
    ∃ v : V, degree R v = 2 ∨ degree R v = 4 := by
  by_contra absent
  push Not at absent
  have nonpositive (v : V) : 6 - (degree R v : ℤ) ≤ 0 := by
    have positive := minimum_two R geometry even v
    have missing := absent v
    obtain ⟨k, hk⟩ := even v
    omega
  have total : (∑ v : V, (6 - (degree R v : ℤ))) ≤ 0 :=
    Finset.sum_nonpos (fun v _ => nonpositive v)
  rw [curvature R geometry] at total
  omega

/-- Prefer degree two. A fold is supplied only when every vertex has degree
at least four, the guard required for the nondegenerate folding operation. -/
theorem ordered_supply (geometry : Geometry R) (even : EvenDegrees R) :
    (∃ v : V, degree R v = 2) ∨
      ((∀ v : V, 4 ≤ degree R v) ∧ ∃ v : V, degree R v = 4) := by
  by_cases two : ∃ v : V, degree R v = 2
  · exact Or.inl two
  · apply Or.inr
    constructor
    · intro v
      have positive := minimum_two R geometry even v
      have different : degree R v ≠ 2 := fun eq => two ⟨v, eq⟩
      obtain ⟨k, hk⟩ := even v
      omega
    · obtain ⟨v, small | four⟩ := low_degree R geometry even
      · exact False.elim (two ⟨v, small⟩)
      · exact ⟨v, four⟩

theorem vertex_count_at_least_six (geometry : Geometry R)
    (four : ∀ v : V, 4 ≤ degree R v) : 6 ≤ Fintype.card V := by
  have bound : (∑ v : V, (6 - (degree R v : ℤ))) ≤ ∑ _v : V, (2 : ℤ) := by
    apply Finset.sum_le_sum
    intro v _
    have lower := four v
    omega
  rw [curvature R geometry] at bound
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  omega

/-- The simple-graph input is a special case of the multigraph domain. -/
def ofSimple {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Geometry rotation.toRotationSystem where
  connected := by
    convert sphere.connected using 1
    ext u v
    constructor
    · rintro ⟨d, rfl, rfl⟩
      exact d.adj
    · intro adjacent
      exact ⟨⟨(u, v), adjacent⟩, rfl, rfl⟩
  cyclic := by
    intro left right same
    exact (sphere.cyclic left.fst).2 rfl same.symm
  euler := sphere.euler
  triangles := sphere.triangles

end
end FourColor.EulerianSphere
