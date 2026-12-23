import Mettapedia.Combinatorics.WitnessRigidity.ChordIdentity

/-!
# A shear preserving legality separates the two sets of variables
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I J : Type*} [DecidableEq I] {B : Word I →ₗ[F] Word I →ₗ[F] (J → F)}
  {d : J → F} {i j : I}

omit [DecidableEq I] in
theorem line_dual {x y : J → F} (n : y ≠ 0)
    (h : ∀ μ : Form (J → F), μ y = 0 → μ x = 0) : ∃ t : F, x = t • y := by
  obtain ⟨j,g⟩ := Function.ne_iff.mp n
  have nz : y j ≠ 0 := g
  refine ⟨x j / y j,funext fun k => ?_⟩
  let f : Form (J → F) := coord k - (y k / y j) • coord j
  have e : f y = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
  have a : x k - y k / y j * x j = 0 := h f e
  change x k = x j / y j * y k
  rw [sub_eq_zero.mp a]
  ring

variable [Fintype I]

theorem local_narrow (p : Test d 0 B) (h : narrow B i)
    (μ : Form (J → F)) (z : μ (square B i) = 0) :
    μ (crossTerm B (horizontal i) (upright i)) = 0 := by
  let c : Word I := base (fun _ => 1)
  have s : signs c := by intro k; simp [c,base]
  have e := confined p (flip_signs s i) h z
  rw [turn_D,map_add,confined p s h z,zero_add,R,show ray c i = horizontal i by rfl] at e
  exact e

variable [Fintype J] [DecidableEq J]

theorem at_site (small : Fintype.card J ≤ Fintype.card I) (p : Test d 0 B) (i : I) :
    ∃ t : F, crossTerm B (horizontal i) (upright i) = t • square B i := by
  have n := square_ne p i
  rw [diagonal_value,neg_ne_zero] at n
  apply line_dual n
  intro μ z
  by_contra v
  apply v
  refine local_narrow p ?_ μ z
  intro k
  apply line_dual n
  intro f g
  have rule (w : Form (J → F)) (e : w (square B i) = 0) :
      w (crossTerm B (horizontal i) (upright i)) *
        w (crossTerm B (upright i) (upright k)) = 0 := by
    simpa only [e,zero_mul,zero_add] using symmetric_square small p i k w
  have a := (mul_eq_zero.mp (rule μ z)).resolve_left v
  by_cases b : f (crossTerm B (horizontal i) (upright i)) = 0
  · have u := rule (μ + f) (by rw [LinearMap.add_apply,z,g,add_zero])
    rw [LinearMap.add_apply,LinearMap.add_apply,a,b,add_zero,zero_add] at u
    exact (mul_eq_zero.mp u).resolve_left v
  exact (mul_eq_zero.mp (rule f g)).resolve_left b

theorem shear (small : Fintype.card J ≤ Fintype.card I) (p : Test d 0 B) :
    ∃ t : I → F, ∀ i j, crossTerm B (horizontal i + t i • upright i) (upright j) = 0 := by
  choose t ht using at_site small p
  refine ⟨t,fun i j => ?_⟩
  have n := square_ne p i
  rw [diagonal_value,neg_ne_zero] at n
  apply Trace.annihilate _ n
  intro μ
  have g := symmetric_square small p i j μ
  rw [ht,map_smul,smul_eq_mul] at g
  have e : crossTerm B (horizontal i + t i • upright i) (upright j) =
      crossTerm B (horizontal i) (upright j) + t i • crossTerm B (upright i) (upright j) := by
    simp only [crossTerm,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add]
    abel
  rw [e,map_add,map_smul,smul_eq_mul]
  linear_combination g

end Mettapedia.Combinatorics.WitnessRigidity.Chord
