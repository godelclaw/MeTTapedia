import Mettapedia.Combinatorics.WitnessRigidity.PairReadFixed

/-!
# The sharp nonadaptive cost for simultaneous two-bit parities
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

open Circuit
variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J]

def pairSign (x y : Bool) : F := if x = y then 1 else -1

def answers (b : B) : Finset (B × Bool) → F :=
  value pairSign (b,false) (b,true)

omit [Fintype B] in
theorem reversed (b : B) : answers b = value pairSign (b,true) (b,false) := by
  ext x
  simp [answers,value,pairSign,eq_comm]

theorem fixed_cost {a : B × Bool → J → F} (h : ∀ b, Reads a (answers b)) :
    Fintype.card B ≤ Fintype.card J := by
  let π (i : B × Bool) := (i.1,!i.2)
  have hπ : Function.Involutive π := by rintro ⟨b,t⟩; simp [π]
  have ne (i : B × Bool) : π i ≠ i := by rcases i with ⟨b,_|_⟩ <;> simp [π]
  have t := matching_bound (K := F) (a := a) hπ ne (by
    rintro ⟨b,t⟩
    refine ⟨pairSign,by unfold Coupled; decide,?_⟩
    cases t
    · exact h b
    simpa only [reversed,π,Bool.not_true] using h b)
  rw [Fintype.card_prod,Fintype.card_bool,finrank_pi] at t
  omega

def count (i : B × Bool) (b : B) : F := if i.1 = b then 1 else 0

theorem count_value (x : Finset (B × Bool)) (b : B) :
    sketch count x b = bit F (b,true) x + bit F (b,false) x := by
  rw [sketch,Finset.sum_apply]
  have t : x = univ.filter (fun i => i ∈ x) := by ext; simp
  conv_lhs => rw [t,sum_filter,← univ_product_univ,sum_product_right,Fintype.sum_bool]
  simp only [count,bit]
  rw [sum_eq_single_of_mem b (mem_univ _),sum_eq_single_of_mem b (mem_univ _)]
  · simp
  all_goals intro j _ n; simp [n]

theorem fixed_attained (b : B) : Reads count (answers b) := by
  intro y
  refine ⟨_,constant (if y b = 1 then (-1:F) else 1),?_⟩
  intro x hx
  change sketch count x = y at hx
  rw [← hx,count_value]
  by_cases a : (b,true) ∈ x <;> by_cases k : (b,false) ∈ x <;>
    simp [answers,value,pairSign,bit,a,k,show (1:F)+1 ≠ 1 by decide]

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
