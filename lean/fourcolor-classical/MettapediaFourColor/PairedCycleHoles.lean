import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-!
# Two unmatched vertices of an even paired cycle have opposite parity

Actual disjoint neighbouring pairs cover every vertex except the two
retained tips. Alternating signs cancel on every pair and on the complete
even cycle. The tips therefore have opposite signs. With the first tip at
zero, both intervening paths have even length. No bounded list of pairings
or graph instances is used.
-/
namespace FourColor.PairedCycleHoles

open SimpleGraph Finset
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {n : ℕ}

def weight (i : Fin (2 * n + 2)) : ℤ := (-1) ^ i.val

theorem successor (i : Fin (2 * n + 2)) : weight (i + 1) = -weight i := by
  have value : (i + 1).val = (i.val + 1) % (2 * n + 2) := by
    rw [Fin.val_add,Fin.val_one]
  by_cases before : i.val + 1 < 2 * n + 2
  · simp only [weight,value,Nat.mod_eq_of_lt before,pow_succ]
    ring
  · have last : i.val + 1 = 2 * n + 2 := by have := i.isLt; omega
    have atOdd : Odd i.val := ⟨n,by omega⟩
    simp only [weight,value,last,Nat.mod_self,pow_zero,atOdd.neg_one_pow,neg_neg]

theorem adjacent_cancel (i j : Fin (2 * n + 2))
    (edge : (cycleGraph (2 * n + 2)).Adj i j) : weight i + weight j = 0 := by
  rcases cycleGraph_adj.mp edge with first | second
  · have same : i = j + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp first
    rw [same,successor]
    omega
  · have same : j = i + 1 := by simpa only [add_comm] using sub_eq_iff_eq_add.mp second
    rw [same,successor]
    omega

variable {P : Type*} [Finite P]
  (endpoint : P × Bool → Fin (2 * n + 2)) (injective : Function.Injective endpoint)
  (paired : ∀ p, (cycleGraph (2 * n + 2)).Adj (endpoint (p, false)) (endpoint (p, true)))
  (a b : Fin (2 * n + 2)) (different : a ≠ b)
  (covers : ∀ i, (∃ p, endpoint p = i) ↔ i ≠ a ∧ i ≠ b)

local instance : Fintype P := Fintype.ofFinite P

include injective paired different covers in
theorem tips_cancel : weight a + weight b = 0 := by
  let active : Finset (Fin (2 * n + 2)) := univ.image endpoint
  have member (i : Fin (2 * n + 2)) : i ∈ active ↔ i ≠ a ∧ i ≠ b := by
    simpa only [active,mem_image,mem_univ,true_and] using covers i
  have disjoint : Disjoint active {a,b} := by
    apply Finset.disjoint_left.mpr
    intro i inside tips
    obtain ⟨notA,notB⟩ := (member i).mp inside
    simp only [mem_insert,mem_singleton] at tips
    exact tips.elim notA notB
  have split : (univ : Finset (Fin (2 * n + 2))) = active ∪ {a,b} := by
    ext i
    simp only [mem_univ,mem_union,member,mem_insert,mem_singleton,true_iff]
    tauto
  have zero : ∑ i ∈ active, weight i = 0 := by
    rw [show active = univ.image endpoint from rfl,
      sum_image (fun _ _ _ _ same => injective same)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp_rw [add_comm (weight (endpoint (_, true))) (weight (endpoint (_, false)))]
    simp only [adjacent_cancel _ _ (paired _),sum_const_zero]
  have full := Fin.sum_neg_one_pow ℤ (2 * n + 2)
  rw [ite_eq_left (show Even (2 * n + 2) from ⟨n + 1,by omega⟩)] at full
  change ∑ i : Fin (2 * n + 2), weight i = 0 at full
  rw [split,sum_union disjoint,zero,sum_pair different,zero_add] at full
  exact full

include injective paired different covers in
theorem even_paths (atZero : a = 0) : ∃ k : ℕ, k ≤ n ∧
    b.val = 2 * k + 1 ∧ b.val - 1 = 2 * k ∧
      (2 * n + 2) - b.val - 1 = 2 * (n - k) := by
  have cancel := tips_cancel endpoint injective paired a b different covers
  subst a
  have sign : (-1 : ℤ) ^ b.val = -1 := by
    simp only [weight,Fin.val_zero,pow_zero] at cancel
    omega
  have odd : Odd b.val := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)).mp sign
  obtain ⟨k,count⟩ := odd
  refine ⟨k,?_,by omega,by omega,?_⟩
  · have := b.isLt
    omega
  · have := b.isLt
    omega

end
end FourColor.PairedCycleHoles
