import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionFormula
import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsSpace

/-!
# Specializing to arbitrary monomial entries

The images of the variables may coincide. They may also vanish.
One term in the generic determinant gives at most one term after
specialization, including in positive characteristic.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open MonomialChart

variable {τ : Type*} [Field K]

theorem tiny_mul {p q : Poly σ K} (hp : p.support.card ≤ 1) (hq : q.support.card ≤ 1) :
    (p*q).support.card ≤ 1 := by
  exact ((card_le_card (support_mul p q)).trans Finset.card_add_le).trans
    ((Nat.mul_le_mul hp hq).trans (by decide))

theorem tiny_pow {p : Poly σ K} (hp : p.support.card ≤ 1) (n : ℕ) :
    (p ^ n).support.card ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact tiny_mul ih hp

theorem tiny_prod (x : Finset I) (f : I → Poly σ K) (h : ∀ i, (f i).support.card ≤ 1) :
    (∏ i ∈ x, f i).support.card ≤ 1 := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert i x hi ih => rw [prod_insert hi]; exact tiny_mul (h i) ih

theorem substitute (z : σ → Poly τ K) (single : ∀ i, (z i).support.card ≤ 1) (p : Poly σ K) :
    ((eval₂Hom C z) p).support.card ≤ p.support.card := by
  have sum := congrArg (eval₂Hom C z) p.as_sum
  rw [map_sum] at sum
  rw [sum]
  refine ((card_le_card support_sum).trans Finset.card_biUnion_le).trans ?_
  apply le_trans _ (show ∑ _ ∈ p.support, (1 : ℕ) ≤ p.support.card by simp)
  apply Finset.sum_le_sum
  intro m _
  rw [eval₂Hom_monomial]
  refine tiny_mul ?_ (tiny_prod m.support _ (fun i => tiny_pow (single i) (m i)))
  rw [C_apply]
  exact (card_le_card support_monomial_subset).trans (by simp)

variable {s : Finset (Fin r)} {D : Table r J K}

theorem specialize (A : Table r J (Poly σ K))
    (fixed : ∀ i : s, A i.val = C ∘ D i.val)
    (tiny : ∀ i ∉ s, ∀ k, (A i k).support.card ≤ 1) (j : Fin r → J) :
    (minors A j).support.card ≤ (minors (hybrid s D) j).support.card := by
  let z : Labels r J → Poly σ K := fun p =>
    if p.1 ∈ s then 0 else p.2.elim 0 (A p.1)
  have single : ∀ p, (z p).support.card ≤ 1 := by
    rintro ⟨i,_ | k⟩
    · simp [z]
    by_cases h : i ∈ s
    · simp [z,h]
    simpa [z,h] using tiny i h k
  have eq : (hybrid s D).map (eval₂Hom C z) = A := by
    ext i k : 1
    by_cases h : i ∈ s
    · have e := congrFun (fixed ⟨i,h⟩) k
      simpa [hybrid,h] using e.symm
    simp [hybrid,h,z]
  have le := substitute z single (minors (hybrid s D) j)
  rwa [map_minors,eq] at le

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
