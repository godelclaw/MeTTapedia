import Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuDeletion

/-!
# A one-negation verifier with maximally expensive choice on the entire cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
open Finset InversionBatches SharedNot
open scoped Classical

variable {A B T J : Type*}

noncomputable section

variable [Fintype A] [Fintype B] {u : T → A} {v : T → B}
    {x y : Finset A × Finset B} {w : Option (Option T)} {n k : ℕ}

def input (A B : Type*) [Fintype A] [Fintype B] : Pool (Cube A B) := together wires wires

theorem read_order : OrderReads (input A B) := wires_read.together wires_read

theorem arbitrary {W : Type*} {R : Cube A B → W → Prop}
    (h : ∀ x, ∃ w, R x w) : Nonempty (Schedule R (Fintype.card A + Fintype.card B + 1)) := by
  choose f hf using h
  refine ⟨f,fun x => x.1.card + x.2.card,hf,?_,?_,?_⟩
  · intro x
    exact Nat.lt_succ_of_le (Nat.add_le_add (card_le_univ _) (card_le_univ _))
  · intro x y le
    exact Nat.add_le_add (card_le_card le.1) (card_le_card le.2)
  · intro x y le he
    have hu := card_le_card le.1
    have hv := card_le_card le.2
    exact congrArg f (Prod.ext (eq_of_subset_of_card_le le.1 (by omega))
      (eq_of_subset_of_card_le le.2 (by omega)))

variable [Nonempty A] [Nonempty B]

theorem exact (hu : Function.Surjective u) (hv : Function.Surjective v) :
    Nonempty (Schedule (Valid u v) n) ↔ Fintype.card A + Fintype.card B < n := by
  refine ⟨fun ⟨s⟩ => lower s,fun hn => ?_⟩
  obtain ⟨s⟩ := arbitrary (total hu hv)
  exact ⟨s.weaken hn⟩

theorem separation [Fintype J] {e : Label T → J → Bool} (he : Code e)
    (hu : Function.Surjective u) (hv : Function.Surjective v) :
    (∀ x, ∃ w, Valid u v x w) ∧ Verifies (input A B) e (Valid u v) 1 ∧
    (∀ k, Selects (input A B) e (Valid u v) k ↔ Fintype.card A + Fintype.card B < 2^k) :=
  ⟨total hu hv, (verify_iff read_order he).mpr (convex _ _),
    fun _ => (select_iff read_order he).trans (exact hu hv)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SwitchMenu
