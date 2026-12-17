import Mettapedia.Combinatorics.WitnessRigidity.ObservationTensor

/-!
# Contraction by moment certificates

Pair every component except one with a local test. Each vanishing
order lowers the degree on the remaining component by that amount.
This holds for arbitrary readings and arbitrary coefficient fields.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J X K : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  {V : Set (X → K)} {μ : J → X → K} {D : J → ℕ} {d n : ℕ}
  {f : (J → X) → K} {j : J}

def localPower (J : Type*) (V : Set (X → K)) (n : ℕ) :=
  power (localReads (fun _ : J => V)) n

def contract (j : J) (μ : J → X → K) (f : (J → X) → K) (x : X) :=
  ∑ t ∈ univ.filter (fun t : J → X => t j = x), (∏ i ∈ univ.erase j, μ i (t i)) * f t

theorem contract_pair (ν : X → K) :
    pair ν (contract j μ f) = pair (tensor (Function.update μ j ν)) f := by
  classical
  unfold pair contract
  simp_rw [mul_sum]
  have e (x : X) (t : J → X) (h : t j = x) :
      ν x * ((∏ i ∈ univ.erase j, μ i (t i)) * f t) =
        tensor (Function.update μ j ν) t * f t := by
    rw [tensor,← mul_prod_erase _ _ (mem_univ j),Function.update_self,h,mul_assoc]
    congr 2
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  refine Eq.trans ?_ (sum_fiberwise univ (fun t : J → X => t j)
    (fun t => tensor (Function.update μ j ν) t * f t))
  exact sum_congr rfl fun x _ => sum_congr rfl fun t ht => e x t (mem_filter.mp ht).2

theorem contract_sub (f g : (J → X) → K) :
    contract j μ (f-g) = contract j μ f - contract j μ g := by
  ext x
  simp [contract,mul_sub,sum_sub_distrib]

theorem contract_tensor (v : J → X → K) :
    contract j μ (tensor v) = fun x => (∏ i ∈ univ.erase j, pair (μ i) (v i)) * v j x := by
  classical
  funext x
  have e := contract_pair (j := j) (μ := μ) (f := tensor v) (Pi.single x 1)
  rw [pair_tensor,← mul_prod_erase _ _ (mem_univ j),Function.update_self] at e
  have b : ∏ i ∈ univ.erase j, pair (Function.update μ j (Pi.single x 1) i) (v i) =
      ∏ i ∈ univ.erase j, pair (μ i) (v i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [b,mul_comm] at e
  simpa [pair,Pi.single_apply,ite_mul] using e

theorem contract_power (hf : f ∈ localPower J V n)
    (hm : ∀ i ∈ univ.erase j, Order V (μ i) (D i))
    (bound : n ≤ (∑ i ∈ univ.erase j, D i) + d) :
    contract j μ f ∈ power V d := by
  by_contra h
  obtain ⟨ν,hν,ne⟩ := separate h
  have ok (i) : Order V (Function.update μ j ν i) (Function.update D j (d+1) i) := by
    by_cases e : i = j
    · subst i
      simpa using hν
    simpa [e] using hm i (mem_erase.mpr ⟨e,mem_univ _⟩)
  have size : n < ∑ i, Function.update D j (d+1) i := by
    rw [← add_sum_erase _ _ (mem_univ j),Function.update_self]
    have eq : ∑ i ∈ univ.erase j, Function.update D j (d+1) i =
        ∑ i ∈ univ.erase j, D i :=
      sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    omega
  rw [contract_pair] at ne
  exact ne ((Order.tensor_order (V := fun _ : J => V) ok).vanish size hf)

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
