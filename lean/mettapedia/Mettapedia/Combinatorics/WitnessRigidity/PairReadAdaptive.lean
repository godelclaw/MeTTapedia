import Mettapedia.Combinatorics.WitnessRigidity.PairReadThree

/-!
# Composition of adaptive three-sign procedures
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

open Circuit
variable {X J B : Type*} {V : Set (X → F)} {S : Set X}
  {p : B → X → F} {w : B → ℕ}

theorem triples (A : Finset J) (u : J → X → Fin 3 → F)
    (low : ∀ i j, (fun x => u i x j) ∈ power V 1)
    (sgn : ∀ i x j, u i x j = 1 ∨ u i x j = -1)
    (read : ∀ U : Set X, U ⊆ S → (∀ i ∈ A, ∀ x ∈ U, ∀ y ∈ U, u i x = u i y) →
      ∀ b, Circuit.Fits V U (w b) (p b)) :
    Queries p w V S (2*#A) := by
  classical
  induction A using Finset.induction_on generalizing S with
  | empty => rw [card_empty,mul_zero]; exact .leaf (read _ (Set.Subset.refl _) (by simp))
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi,Nat.mul_succ]
    apply Queries.node (fits (first_low (u := u i) (low i)))
    intro a
    apply Queries.node (fits (second_low (u := u i) (low i) a))
    intro b
    apply ih
    intro U sub eq
    apply read U (fun x hx => (sub hx).1.1)
    intro j hj x hx y hy
    rcases mem_insert.mp hj with rfl|h
    · obtain ⟨⟨_,xt⟩,xd⟩ := sub hx
      obtain ⟨⟨_,yt⟩,yd⟩ := sub hy
      exact injective (sgn _ _) (sgn _ _) (xt.trans yt.symm) (by
        rw [xt,yt]; exact xd.trans yd.symm)
    exact eq j h x hx y hy

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
