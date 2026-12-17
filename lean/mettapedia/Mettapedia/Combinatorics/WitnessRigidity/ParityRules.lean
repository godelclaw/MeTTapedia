import Mettapedia.Combinatorics.WitnessRigidity.ParityClosure
import Mettapedia.Combinatorics.WitnessRigidity.ParityScalar
import Mettapedia.Combinatorics.WitnessRigidity.InterpolationEquality

/-!
# Scalar optimality and two-value closure for parity prediction

The linear spaces of observations consist of linear combinations
of raw signs in each block. Translation is free in the interpolation
theorem. The two-value condition follows from degree-two closure.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Observation Interpolation

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def asRule (L : Type*) [Fintype L] : (L → F) →ₗ[F] ((L → Bool) → F) where
  toFun A := signedSum A univ
  map_add' A D := by funext x; simp [signedSum,mul_add,sum_add_distrib]
  map_smul' c A := by funext x; simp [signedSum,mul_left_comm,mul_sum]

def space (B L : Type*) [Fintype L] (_ : B) := (asRule L).range

def goals (B L : Type*) [Fintype L] (_ : B) := signedParity (L := L)

def signs (B : Type*) (_ : B) := {t : F | t*t = 1}

omit [Fintype B] [DecidableEq B] in
theorem scalar_mass (A : L → F) (c : F) :
    (𝔼 x, hit (signedParity x - asRule L A x = c)) = atomMass A univ c 1 := by
  refine expect_congr rfl fun x _ => congrArg hit (propext ?_)
  rw [sub_eq_iff_eq_add,one_mul]
  exact eq_comm

omit [Fintype B] [DecidableEq B] in
theorem block_limit (B : Type*) (size : 8 ≤ Fintype.card L) :
    Single (space B L) (goals B L) (fun _ => 1/2) := by
  rintro i _ ⟨A,rfl⟩ c
  rw [show goals B L i = signedParity from rfl,scalar_mass]
  exact (scalar A c size).1

omit [Fintype B] [DecidableEq B] in
theorem block_optimal (B : Type*) (size : 8 ≤ Fintype.card L) :
    Safe (space B L) (goals B L) (signs B) := by
  rintro i _ ⟨A,rfl⟩ c eq x
  rw [show goals B L i = signedParity from rfl,scalar_mass] at eq
  have ok := (scalar A c size).2 eq x
  change (signedSum A univ x + c)*(signedSum A univ x + c) = 1
  rwa [add_comm]

omit [DecidableEq B] [DecidableEq L] in
theorem rule_low (q : Rule (space B L)) : q.eval ∈ power (raw B L) 1 := by
  let P := power (raw B L) 1
  have each (b : B) : (fun x : B → L → Bool => (q.term b).val (x b)) ∈ P := by
    obtain ⟨A,eq⟩ := (q.term b).property
    have e : (fun x : B → L → Bool => (q.term b).val (x b)) =
        ∑ j, (A j) • (fun x => spin F (x b j)) := by
      funext x
      rw [← eq]
      simp [asRule,signedSum,Finset.sum_apply,mul_comm]
    rw [e]
    exact P.sum_mem fun j _ => P.smul_mem _ (observe ⟨(b,j),rfl⟩)
  have e : q.eval = (fun _ => q.offset) +
      ∑ b, (fun x => (q.term b).val (x b)) := by
    funext x
    simp [Rule.eval,Finset.sum_apply]
  rw [e]
  exact P.add_mem (constant _) (P.sum_mem fun b _ => each b)

theorem two_values (size : 6 ≤ Fintype.card L) : Two (space B L) (goals B L) (signs B) := by
  intro S R safe q a c pair x
  have full := agreement_complete (S := S) (d := 2) (r := 1) (g := fun b => (R b).eval)
    (by omega) (fun i _ => rule_low (R i)) safe
  have low (v : F) := (power (raw B L) 1).sub_mem (rule_low q) (constant v)
  have prod := multiply (low a) (low c)
  have e : (q.eval x - a) * (q.eval x - c) = 0 := by
    apply full x _ prod
    intro y hy
    exact mul_eq_zero.mpr ((pair y hy).imp sub_eq_zero.mpr sub_eq_zero.mpr)
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
