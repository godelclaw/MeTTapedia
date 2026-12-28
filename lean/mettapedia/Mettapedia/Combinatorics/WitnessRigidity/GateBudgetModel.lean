import Mettapedia.Combinatorics.WitnessRigidity.SharedNotExact

/-!
# Counting binary gates separately from shared negations in a straight-line circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GateBudget
open Finset InversionBatches SharedNot
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U D E : Pool X} {p q r f : X → Bool} {e : Y → X}
    {a b k n m i j : ℕ}

def constants (X : Type*) : Pool X := {fun _ => false, fun _ => true}
def start (S : Pool X) := S ∪ constants X

def binary (b : Bool) (p q : X → Bool) (x : X) :=
  if b then p x && q x else p x || q x

def flip (p : X → Bool) (x : X) := !p x

/-- A topologically ordered circuit, including all intermediate signals.
The last two indices count NOT gates and binary gates, respectively. -/
inductive Builds : Pool X → Pool X → ℕ → ℕ → Prop
  | stop (S : Pool X) : Builds S S 0 0
  | bin {S T : Pool X} {k n : ℕ} {p q : X → Bool} (b : Bool) (hp : p ∈ S) (hq : q ∈ S)
      (rest : Builds (insert (binary b p q) S) T k n) : Builds S T k (n+1)
  | inv {S T : Pool X} {k n : ℕ} {p : X → Bool} (hp : p ∈ S) (rest : Builds (insert (flip p) S) T k n) :
      Builds S T (k+1) n

def Cost (S : Pool X) (f : X → Bool) (k n : ℕ) :=
  ∃ T : Pool X, Builds (start S) T k n ∧ f ∈ T

theorem Builds.sub (h : Builds S T k n) : S ⊆ T := by
  induction h with
  | stop => exact Subset.refl _
  | bin _ _ _ _ ih | inv _ _ ih => exact (subset_insert _ _).trans ih

theorem Builds.chain (h : Builds S T k n) (g : Builds T U i j) :
    Builds S U (k+i) (n+j) := by
  induction h with
  | stop => simpa using g
  | bin b hp hq _ ih =>
    rw [Nat.succ_add]
    exact .bin b hp hq (ih g)
  | inv hp _ ih =>
    rw [Nat.succ_add]
    exact .inv hp (ih g)

theorem Builds.enlarge (h : Builds S T k n) (hs : S ⊆ U) :
    ∃ V, Builds U V k n ∧ T ⊆ V := by
  induction h generalizing U with
  | stop => exact ⟨_,.stop _,hs⟩
  | bin b hp hq _ ih =>
    obtain ⟨V,hv,ht⟩ := ih (insert_subset_insert _ hs)
    exact ⟨V,.bin b (hs hp) (hs hq) hv,ht⟩
  | inv hp _ ih =>
    obtain ⟨V,hv,ht⟩ := ih (insert_subset_insert _ hs)
    exact ⟨V,.inv (hs hp) hv,ht⟩

theorem Cost.more (h : Cost S f k n) (hs : start S ⊆ start T) : Cost T f k n := by
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨V,hv,he⟩ := hu.enlarge hs
  exact ⟨V,hv,he hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.GateBudget
