import Mettapedia.Combinatorics.WitnessRigidity.TopMonomial

/-!
# Extracting a top term by a finite-field sum

Multiply by the complementary monomial and sum over the grid.
Chevalley–Warning summation kills the error. A competing leading
term of the same or smaller weight misses at least one exponent.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Top
open Finset MvPolynomial
variable {K I : Type*} [Field K] [Fintype I]

variable [Fintype K]
local notation "q" => Fintype.card K

def fits (K : Type*) [Fintype K] (a : I → ℕ) := ∀ i, a i < Fintype.card K

def probe (a : I → ℕ) (x : I → K) := ∏ i, x i ^ (q - 1 - a i)

theorem final_power (K : Type*) [Field K] [Fintype K] :
    ∑ x : K, x ^ (Fintype.card K - 1) = -1 := by
  classical
  have t (x : K) : x ^ (Fintype.card K - 1) = 1 - if x = 0 then 1 else 0 := by
    by_cases h : x = 0
    · have a : 1 < Fintype.card K := Fintype.one_lt_card
      rw [h,zero_pow (by omega)]
      simp
    simp [h,FiniteField.pow_card_sub_one_eq_one _ h]
  simp [t,sum_sub_distrib]

variable {a b : I → ℕ} {f : (I → K) → K} [DecidableEq I]

theorem lower_zero (w : weight b ≤ weight a) (ok : fits K a)
    {e : MvPolynomial I K} (h : Below (weight b) e) :
    ∑ x, probe a x * eval x e = 0 := by
  rcases h with rfl|u
  · simp
  let c (i) := q - 1 - a i
  have t : weight c + weight a = (q - 1) * Fintype.card I := by
    rw [weight,weight,← sum_add_distrib,sum_const_nat (m := q-1) (fun i _ =>
      Nat.sub_add_cancel (Nat.le_sub_one_of_lt (ok i))),card_univ,mul_comm]
  have low := (totalDegree_mul (term K c) e).trans_lt
    (Nat.add_lt_add_of_le_of_lt (term_bound K c) (u.trans_le w))
  rw [t] at low
  simpa only [map_mul,term_eval,c,probe] using sum_eval_eq_zero _ low

theorem dual (p : Lead f b) (w : weight b ≤ weight a) (ok : fits K a) :
    ∑ x, probe a x * f x = if b = a then (-1 : K) ^ Fintype.card I else 0 := by
  obtain ⟨e,h,r⟩ := p
  simp only [r,mul_add,sum_add_distrib,lower_zero w ok h,add_zero]
  let c (i) := q - 1 - a i + b i
  have e' : (∑ x : I → K, probe a x * ∏ i, x i ^ b i) =
      ∏ i, ∑ z : K, z ^ c i := by
    rw [Fintype.prod_sum (fun i (z : K) => z ^ c i)]
    simp only [c,pow_add,prod_mul_distrib,probe]
  rw [e']
  split
  next eq =>
    have u (i : I) : c i = q - 1 := by
      dsimp [c]
      rw [eq,Nat.sub_add_cancel (Nat.le_sub_one_of_lt (ok i))]
    simp only [u,final_power,prod_const,card_univ]
  next ne =>
    obtain ⟨j,l⟩ : ∃ j, b j < a j := by
      by_contra! h
      obtain ⟨j,u⟩ := Function.ne_iff.mp ne
      exact w.not_gt (sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,lt_of_le_of_ne (h j) (Ne.symm u)⟩)
    have z := ok j
    exact prod_eq_zero (mem_univ j) (FiniteField.sum_pow_lt_card_sub_one K _ (by dsimp [c]; omega))

end Mettapedia.Combinatorics.WitnessRigidity.Top
