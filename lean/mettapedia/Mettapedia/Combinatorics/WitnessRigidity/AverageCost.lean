import Mettapedia.Combinatorics.WitnessRigidity.ValueCost

/-!
# Error bounds from families of local moment tests

The tests can overlap. We pay only the sum of their costs
at each point. A local lower bound for approximating a
scaled target transfers to an exponential bound for powers.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J X K C : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype C]
  {N : K → ℕ} {a D d n b : ℕ} {w : X → ℕ} {μ : C → X → K} {σ : K}

def copiesOf {Y : Type*} [CommMonoid Y] (J : Type*) [Fintype J]
    (v : X → Y) (t : J → X) := ∏ i, v (t i)

theorem erase_sum (j : J) (u : J → C → ℕ) :
    (∑ c : J → C, ∏ i ∈ univ.erase j, u i (c i)) =
      Fintype.card C * ∏ i ∈ univ.erase j, ∑ k, u i k := by
  let v : J → C → ℕ := Function.update u j (fun _ => 1)
  have he (c : J → C) : (∏ i ∈ univ.erase j, u i (c i)) = ∏ i, v i (c i) := by
    rw [← mul_prod_erase _ _ (mem_univ j),show v j (c j) = 1 by simp [v],one_mul]
    exact prod_congr rfl fun i hi => by simp [v,(mem_erase.mp hi).1]
  simp_rw [he]
  rw [← Fintype.prod_sum v,← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · simp [v]
  exact prod_congr rfl fun i hi => by simp [v,(mem_erase.mp hi).1]

omit [Field K] in
theorem overlap (h : ∀ x, ∑ c, N (μ c x) ≤ a * w x) (j : J) (t : J → X) :
    (∑ c : J → C, w (t j) * ∏ i ∈ univ.erase j, N (μ (c i) (t i))) ≤
      Fintype.card C * a^(Fintype.card J - 1) * copiesOf J w t := by
  rw [← mul_sum,erase_sum j (fun i k => N (μ k (t i)))]
  have l := prod_le_prod' (s := univ.erase j) (fun i _ => h (t i))
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ j),card_univ,
    copiesOf,← mul_prod_erase _ (fun i => w (t i)) (mem_univ j)]
  ring

variable [Fintype X] [DecidableEq X]

theorem ValueCost.average (h : ValueCost N) (capacity : ∀ x, ∑ c, N (μ c x) ≤ a * w x)
    (j : J) (f : (J → X) → K) :
    (∑ c : J → C, score N w (contract j (fun i => μ (c i)) f)) ≤
      Fintype.card C * a^(Fintype.card J - 1) * score N (copiesOf J w) f := by
  refine (sum_le_sum (s := univ) (fun c _ => h.contract_le w j
    (fun i => μ (c i)) f)).trans ?_
  rw [sum_comm,score,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (overlap capacity j t)

/-- The order bound on all but one component leaves d degrees on that component. -/
theorem ValueCost.amplify [Nonempty C] [Nonempty J] (h : ValueCost N)
    {V : Set (X → K)} {v : X → K} {f : (J → X) → K}
    (ord : ∀ c, Order V (μ c) D) (target : ∀ c, pair (μ c) v = σ)
    (capacity : ∀ x, ∑ c, N (μ c x) ≤ a * w x)
    (price : ∀ g ∈ power V d,
      b ≤ score N w (g - fun x => σ^(Fintype.card J - 1) * v x))
    (hf : f ∈ localPower J V n) (degree : n ≤ (Fintype.card J - 1)*D + d) :
    Fintype.card C^(Fintype.card J - 1) * b ≤
      a^(Fintype.card J - 1) * score N (copiesOf J w) (f - copiesOf J v) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have lower (c : J → C) : b ≤ score N w
      (contract j (fun i => μ (c i)) (f - copiesOf J v)) := by
    have read := contract_power (D := fun _ => D) (d := d) (j := j) hf
      (fun i _ => ord (c i)) (by simpa [sum_const_nat,card_erase_of_mem] using degree)
    have e : contract j (fun i => μ (c i)) (copiesOf J v) =
        fun x => σ^(Fintype.card J - 1) * v x := by
      change contract j _ (tensor (fun _ : J => v)) = _
      rw [contract_tensor]
      simp only [target,prod_const,card_erase_of_mem (mem_univ j),card_univ]
    rw [contract_sub,e]
    exact price _ read
  have le := (sum_le_sum (s := univ) (fun c _ => lower c)).trans
    (h.average capacity j (f - copiesOf J v))
  rw [sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fun,
    show Fintype.card C ^ Fintype.card J =
      Fintype.card C * Fintype.card C ^ (Fintype.card J - 1) by
        rw [← pow_succ',Nat.sub_add_cancel Fintype.card_pos],
    mul_assoc,mul_assoc] at le
  exact Nat.le_of_mul_le_mul_left le Fintype.card_pos

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
