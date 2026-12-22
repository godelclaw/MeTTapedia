import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic.Ring

/-!
# Multiplicative leading terms for functions over a field

A leading term is a certificate about values. Any polynomial
representative with the indicated monomial and strictly lower
remainder suffices. Exponents need only fit the field when the
certificate is used for independence.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Top
open Finset MvPolynomial
variable {K I : Type*} [Field K] [Fintype I]

def weight (a : I → ℕ) := ∑ i, a i

noncomputable def term (K : Type*) [Field K] (a : I → ℕ) : MvPolynomial I K :=
  ∏ i, X i ^ a i

def Below (n : ℕ) (p : MvPolynomial I K) := p = 0 ∨ p.totalDegree < n

def Lead (f : (I → K) → K) (a : I → ℕ) :=
  ∃ e : MvPolynomial I K, Below (weight a) e ∧
    ∀ x, f x = (∏ i, x i ^ a i) + eval x e

variable {a b : I → ℕ} {f g : (I → K) → K}

theorem term_bound (K : Type*) [Field K] (a : I → ℕ) :
    (term K a).totalDegree ≤ weight a := by
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => ?_)
  simp

theorem term_eval (a : I → ℕ) (x : I → K) :
    eval x (term K a) = ∏ i, x i ^ a i := by simp [term]

omit [Fintype I] in
theorem Below.add {n : ℕ} {u v : MvPolynomial I K} (h : Below n u) (k : Below n v) :
    Below n (u+v) := by
  rcases h with rfl|a
  · simpa using k
  rcases k with rfl|b
  · exact .inr (by simpa)
  exact .inr ((totalDegree_add _ _).trans_lt (max_lt a b))

omit [Fintype I] in
theorem Below.mul {m n : ℕ} {u v : MvPolynomial I K}
    (h : Below m u) (k : v.totalDegree ≤ n) : Below (m+n) (u*v) := by
  rcases h with rfl|e
  · exact .inl (zero_mul _)
  exact .inr ((totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_lt_of_le e k))

omit [Fintype I] in
theorem Below.bound {m : ℕ} {u : MvPolynomial I K} (h : Below m u) : u.totalDegree ≤ m := by
  rcases h with rfl|a
  · simp
  exact a.le

theorem Lead.mul (u : Lead f a) (v : Lead g b) :
    Lead (fun x => f x * g x) (a+b) := by
  obtain ⟨p,h,e⟩ := u
  obtain ⟨q,k,r⟩ := v
  have t := k.mul (term_bound K a)
  rw [add_comm] at t
  refine ⟨p * term K b + q * term K a + p*q,?_,?_⟩
  · rw [show weight (a+b) = weight a + weight b by simp [weight,sum_add_distrib]]
    exact ((h.mul (term_bound K b)).add t).add (h.mul k.bound)
  intro x
  simp only [e,r,Pi.add_apply,pow_add,prod_mul_distrib,map_add,map_mul,term_eval]
  ring

theorem Lead.one : Lead (fun _ : I → K => 1) 0 :=
  ⟨0,.inl rfl,by simp⟩

theorem Lead.pow (h : Lead f a) (n : ℕ) :
    Lead (fun x => f x ^ n) (n • a) := by
  induction n with
  | zero => simpa using (Lead.one (I := I) (K := K))
  | succ n ih => simpa only [succ_nsmul,pow_succ] using ih.mul h

theorem Lead.product {J : Type*} {u : J → (I → K) → K} {v : J → I → ℕ} (T : Finset J)
    (h : ∀ j, Lead (u j) (v j)) :
    Lead (fun x => ∏ j ∈ T, u j x) (∑ j ∈ T, v j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Lead.one (I := I) (K := K))
  | @insert j S n ih =>
    simpa only [sum_insert n,prod_insert n] using (h j).mul ih

end Mettapedia.Combinatorics.WitnessRigidity.Top
