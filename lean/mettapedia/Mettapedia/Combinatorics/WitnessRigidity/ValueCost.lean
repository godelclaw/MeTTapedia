import Mathlib.Algebra.Field.ZMod
import Mettapedia.Combinatorics.WitnessRigidity.Contract

/-!
# Charging a field value for an error

A cost on field elements may distinguish a false positive
from its negative. Subadditivity and submultiplicativity
suffice for contraction bounds. In prime fields the least
nonnegative residue gives such an asymmetric cost.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J X K : Type*} [Field K] {N : K → ℕ}

structure ValueCost (N : K → ℕ) : Prop where
  zero : N 0 = 0
  one : N 1 ≤ 1
  add : ∀ a b, N (a+b) ≤ N a + N b
  mul : ∀ a b, N (a*b) ≤ N a * N b

theorem residue_cost (p : ℕ) [Fact p.Prime] : ValueCost (ZMod.val (n := p)) :=
  ⟨ZMod.val_zero,by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _,
    ZMod.val_add_le,ZMod.val_mul_le⟩

theorem point_cost (K : Type*) [Field K] [DecidableEq K] :
    ValueCost (fun x : K => if x = 0 then 0 else 1) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro a b
    split_ifs <;> simp_all
  intro a b
  simp only [mul_eq_zero]
  split_ifs <;> grind

theorem ValueCost.sum_le (h : ValueCost N) (S : Finset J) (u : J → K) :
    N (∑ i ∈ S, u i) ≤ ∑ i ∈ S, N (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h.add _ _).trans (Nat.add_le_add_left ih _)

theorem ValueCost.prod_le (h : ValueCost N) (S : Finset J) (u : J → K) :
    N (∏ i ∈ S, u i) ≤ ∏ i ∈ S, N (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h.one
  | @insert j S hj ih =>
    rw [prod_insert hj,prod_insert hj]
    exact (h.mul _ _).trans (Nat.mul_le_mul_left _ ih)

variable [Fintype X]

def score (N : K → ℕ) (w : X → ℕ) (f : X → K) :=
  ∑ x, w x * N (f x)

theorem ValueCost.pair_le (h : ValueCost N) (u v : X → K) :
    N (pair u v) ≤ score N (fun x => N (u x)) v :=
  (h.sum_le univ _).trans (sum_le_sum fun _ _ => h.mul _ _)

variable [DecidableEq X] [Fintype J] [DecidableEq J]

theorem ValueCost.contract_le (h : ValueCost N) (w : X → ℕ) (j : J)
    (μ : J → X → K) (f : (J → X) → K) :
    score N w (contract j μ f) ≤ ∑ t : J → X, w (t j) *
      (∏ i ∈ univ.erase j, N (μ i (t i))) * N (f t) := by
  rw [← sum_fiberwise univ (fun t : J → X => t j)]
  apply sum_le_sum
  intro x _
  refine (Nat.mul_le_mul_left _ (h.sum_le _ _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [(mem_filter.mp ht).2,mul_assoc]
  exact Nat.mul_le_mul_left _ ((h.mul _ _).trans (Nat.mul_le_mul_right _
    (h.prod_le _ (fun i => μ i (t i)))))

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
