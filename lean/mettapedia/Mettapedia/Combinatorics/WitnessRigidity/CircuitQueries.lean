import Mettapedia.Combinatorics.WitnessRigidity.CircuitOptimal
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Adaptive ternary affine queries with polynomial terminal answers

A query may depend on the whole preceding transcript. The leaf
coefficients can depend arbitrarily on that transcript as well.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X B : Type*} {V : Set (X → F)} {S : Set X}
  {p : B → X → F} {w : B → ℕ} {n : ℕ}

inductive Queries (p : B → X → F) (w : B → ℕ) (V : Set (X → F)) : Set X → ℕ → Prop
  | leaf {S : Set X} (read : ∀ b, Fits V S (w b) (p b)) : Queries p w V S 0
  | node {S : Set X} {d : ℕ} {f : X → F} (h : Fits V S 1 f)
      (rest : ∀ a : F, Queries p w V {x ∈ S | f x = a} d) : Queries p w V S (d+1)
  | relax {S : Set X} {d k : ℕ} (le : d ≤ k) (t : Queries p w V S d) : Queries p w V S k

theorem Queries.transfer (q : Queries p w V S n) : Runs p w V S (2*n) := by
  induction q with
  | leaf h => simpa using Runs.finish h
  | node h _ ih =>
    rw [Nat.mul_succ]
    simpa using Runs.ask (s := 2) h (fun _ _ => mem_univ _)
      (by rw [card_univ]; decide) (fun a _ => ih a)
  | relax le _ ih => exact .allow (Nat.mul_le_mul_left _ le) ih

theorem fix_all {I : Type*} (A : Finset I) (u : I → X → F)
    (low : ∀ i, u i ∈ power V 1)
    (read : ∀ U : Set X, U ⊆ S → (∀ i ∈ A, ∀ x ∈ U, ∀ y ∈ U, u i x = u i y) →
      ∀ b, Fits V U (w b) (p b)) : Queries p w V S #A := by
  classical
  induction A using Finset.induction_on generalizing S with
  | empty => rw [card_empty]; exact .leaf (read _ (Set.Subset.refl _) (by simp))
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi]
    apply Queries.node (fits (low i))
    intro a
    apply ih
    intro U sub eq
    apply read U (fun x hx => (sub hx).1)
    intro j hj x hx y hy
    rcases mem_insert.mp hj with rfl|h
    · exact (sub hx).2.trans (sub hy).2.symm
    exact eq j h x hx y hy

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
