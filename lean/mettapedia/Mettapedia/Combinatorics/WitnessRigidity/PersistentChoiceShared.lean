import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceVisible
import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceCriterion

/-!
# Monotone reports with persistent shared negations

The negated signals remain available at every visible history. Their
values are internal. Only reported bits may be decoded at the end.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

variable [Preorder Z]

def Shared (q : X → History a) : ℕ → {Z : Type*} → [Preorder Z] → (X → Z) → Prop
  | 0, _, _, f => ∃ b, Visible a b ∧ ∀ x, b (f x) = q x
  | k+1, Z, _, f => ∃ t : Z → Bool, Monotone t ∧
      Shared q k (fun x => (f x, !t (f x)))

theorem shared_iff (q : X → History a) (k : ℕ) (f : X → Z) :
    Shared q k f ↔ Gates k (compares f) q := by
  induction k generalizing Z with
  | zero =>
    rw [Shared, Gates]
    refine ⟨?_, visible_extension a⟩
    rintro ⟨b, mono, eq⟩ x y le
    rw [← eq, ← eq y]
    exact visible_mono a mono le
  | succ k ih =>
    rw [Shared, Gates]
    constructor
    · rintro ⟨t, mono, rest⟩
      exact ⟨fun x => t (f x), fun _ _ le => mono le, (ih _).mp rest⟩
    rintro ⟨t, mono, rest⟩
    obtain ⟨b, hb, eq⟩ := bit_extension mono
    refine ⟨b, hb, (ih _).mpr ?_⟩
    simp only [eq]
    exact rest

def Early (a : List ℕ) (k : ℕ) [Preorder X] (q : X → History a) :=
  Shared q k (id : X → X)

theorem early_iff [Preorder X] (q : X → History a) :
    Early a k q ↔ Phases (· ≤ ·) q (2^k) :=
  (shared_iff q k id).trans gates_iff

theorem early_allows (a : List ℕ) (k : ℕ) :
    Allows (X := X) (Early a k) (2^k) := fun q => (early_iff q).mpr

theorem early_limits (a : List ℕ) (k : ℕ) :
    Limits (X := X) (Early a k) (2^k) := by
  intro q h T cmp
  obtain ⟨p,hp,inc⟩ := (early_iff q).mp h
  have lab : Labelled (· ⊆ ·) q (2^k) :=
    ⟨p,hp,fun _ _ le => (inc le).2⟩
  exact lab.packing cmp

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
