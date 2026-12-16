import Mettapedia.Combinatorics.WitnessRigidity.Queries

/-!
# From determining sets to nonadaptive query trees

A finite set of queries whose answers determine the desired value
yields a decision tree at that cost. Computation after the queries
is unrestricted.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {Q V A B : Type*} {k : ℕ}

namespace QueryTree

def map (g : A → B) : {k : ℕ} → QueryTree Q V A k → QueryTree Q V B k
  | _, .done a => .done (g a)
  | _, .ask q next => .ask q fun v => (next v).map g

theorem run_map (t : QueryTree Q V A k) (g : A → B) (f : Q → V) :
    (t.map g).run f = g (t.run f) := by
  induction t with
  | done => rfl
  | ask q next ih => exact ih _

theorem gather [Nonempty V] (U : Finset Q) (hk : U.card ≤ k) :
    ∃ t : QueryTree Q V (Q → V) k, ∀ f, ∀ q ∈ U, t.run f q = f q := by
  classical
  induction U using Finset.induction_on generalizing k with
  | empty => exact ⟨.done (fun _ => Classical.arbitrary _), fun _ _ h => (notMem_empty _ h).elim⟩
  | insert q U h ih =>
    rw [card_insert_of_notMem h] at hk
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨t,ht⟩ := ih (k := k) (by omega)
      refine ⟨.ask q (fun v => t.map fun f r => if r = q then v else f r),?_⟩
      intro f r hr
      rw [run,run_map]
      split
      · rename_i he; rw [he]
      · rename_i he; exact ht _ _ ((mem_insert.mp hr).resolve_left he)

/-- The decoder uses uniqueness. A separate algorithm is needed to
guarantee efficient decoding time. -/
theorem determine [Nonempty A] [Nonempty V] (P : A → Prop) (encode : A → Q → V)
    (U : Finset Q) (hk : U.card ≤ k)
    (unique : ∀ a b, P a → P b → (∀ q ∈ U, encode a q = encode b q) → a = b) :
    ∃ t : QueryTree Q V A k, ∀ a, P a → t.run (encode a) = a := by
  classical
  obtain ⟨t,ht⟩ := gather (V := V) U hk
  let ok (f : Q → V) (a : A) := P a ∧ ∀ q ∈ U, f q = encode a q
  refine ⟨t.map (fun f => Classical.epsilon (ok f)), fun a ha => ?_⟩
  rw [run_map]
  have h := Classical.epsilon_spec (show ∃ b, ok (t.run (encode a)) b from
    ⟨a,ha,ht _⟩)
  exact unique _ _ h.1 ha fun q hq => (h.2 q hq).symm.trans (ht _ _ hq)

end QueryTree

end Mettapedia.Combinatorics.WitnessRigidity
