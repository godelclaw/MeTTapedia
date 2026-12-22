import Mettapedia.Combinatorics.WitnessRigidity.TraceGrid

/-!
# Coefficients of a fibre sum in reduced monomials
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def part (a : Fin 3) (t : F) : F :=
  if a = 0 then 1 - t*t else if a = 1 then -t else -1

theorem scalar (u v : F) :
    ∑ a : Fin 3, part a u * v ^ a.val = if u = v then 1 else 0 := by
  revert u v
  decide

omit [Fintype J] [DecidableEq J] in
theorem part_degree {P : Vec I → F} {e : ℕ} (h : Degree P e) (a : Fin 3) :
    Degree (fun x => part a (P x)) ((2-a.val)*e) := by
  fin_cases a
  · have z := (space (id : Vec I → Vec I) (Radix I) (e+e)).sub_mem (constant 1 _) (mul grid h h)
    simpa [part,two_mul,Degree] using! z
  · have z := (space (id : Vec I → Vec I) (Radix I) e).neg_mem h
    simp only [part]
    simpa [← Pi.neg_def,Degree] using! z
  simpa [part] using (constant (I := I) (-1) 0)

def coefficient (P : Vec I → Vec J) (a : Index (Radix J)) (x : Vec I) :=
  ∏ j, part (a j) (P x j)

omit [DecidableEq J] in
theorem coefficient_degree {P : Vec I → Vec J} {e : ℕ}
    (h : ∀ j, Degree (fun x => P x j) e) (a : Index (Radix J)) :
    Degree (coefficient P a) ((2 * Fintype.card J - weight a)*e) := by
  have t := product grid (fun j x => part (a j) (P x j)) (fun j => (2-(a j).val)*e)
    (fun j => part_degree (h j) (a j)) univ
  have s : ∑ j, (2-(a j).val) = 2 * Fintype.card J - weight a := by
    have q : ∑ j, (2-(a j).val) + weight a = 2 * Fintype.card J := by
      rw [weight,← sum_add_distrib]
      have m (j) : 2-(a j).val+(a j).val = 2 :=
        Nat.sub_add_cancel (Nat.le_of_lt_succ (a j).isLt)
      simp [m,mul_comm]
    omega
  rw [← sum_mul,s] at t
  exact t

omit [Fintype I] [DecidableEq I] in
theorem entry (P : Vec I → Vec J) (x : Vec I) (y : Vec J) :
    ∑ a : Index (Radix J), coefficient P a x * term id a y =
      if P x = y then 1 else 0 := by
  let f (j : J) (a : Fin 3) := part a (P x j) * y j ^ a.val
  have t (a : Index (Radix J)) :
      coefficient P a x * term id a y = ∏ j, f j (a j) := by
    rw [coefficient,term,← prod_mul_distrib]
    rfl
  simp_rw [t]
  rw [← Fintype.prod_sum f]
  by_cases z : P x = y
  · simp [f,scalar,z]
  rw [ite_eq_right z]
  obtain ⟨j,n⟩ := Function.ne_iff.mp z
  exact prod_eq_zero (mem_univ j) (by simp [f,scalar,n])

end Mettapedia.Combinatorics.WitnessRigidity.Trace
