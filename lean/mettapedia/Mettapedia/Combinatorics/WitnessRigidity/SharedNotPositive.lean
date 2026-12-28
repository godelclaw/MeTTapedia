import Mettapedia.Combinatorics.WitnessRigidity.SharedNotCircuit

/-!
# Closing a finite stock of wires under positive operations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {S T : Pool X} {p q : X → Bool} {out : X → J → Bool} {k : ℕ}

theorem Computes.enlarge (h : Computes out S k) (hst : S ⊆ T) : Computes out T k := by
  induction h generalizing T with
  | finish h => exact .finish fun j => hst (h j)
  | fixed b _ ih => exact .fixed b (ih (insert_subset_insert _ hst))
  | conj hp hq _ ih => exact .conj (hst hp) (hst hq) (ih (insert_subset_insert _ hst))
  | disj hp hq _ ih => exact .disj (hst hp) (hst hq) (ih (insert_subset_insert _ hst))
  | neg hp _ ih => exact .neg (hst hp) (ih (insert_subset_insert _ hst))

/-- The extra wire can always be computed without consuming a negation. -/
def Positive {J : Type*} (S : Pool X) (p : X → Bool) : Prop :=
  ∀ ⦃T : Pool X⦄, S ⊆ T → ∀ {k : ℕ}, ∀ {out : X → J → Bool},
    Computes out (insert p T) k → Computes out T k

theorem positive_input (h : p ∈ S) : Positive (J := J) S p := by
  intro T hs k out hc
  rwa [insert_eq_of_mem (hs h)] at hc

theorem positive_const (S : Pool X) (b : Bool) : Positive (J := J) S (fun _ => b) :=
  fun {_} _ {_} {_} h => .fixed b h

theorem Positive.join (hp : Positive (J := J) S p) (hq : Positive (J := J) S q) :
    Positive (J := J) S (fun x => p x || q x) := by
  intro T hs k out hc
  apply hp hs
  apply hq (hs.trans (subset_insert _ _))
  refine .disj (mem_insert_of_mem (mem_insert_self p T)) (mem_insert_self _ _) ?_
  exact hc.enlarge (insert_subset_insert _ ((subset_insert _ _).trans (subset_insert _ _)))

theorem Positive.meet (hp : Positive (J := J) S p) (hq : Positive (J := J) S q) :
    Positive (J := J) S (fun x => p x && q x) := by
  intro T hs k out hc
  apply hp hs
  apply hq (hs.trans (subset_insert _ _))
  refine .conj (mem_insert_of_mem (mem_insert_self p T)) (mem_insert_self _ _) ?_
  exact hc.enlarge (insert_subset_insert _ ((subset_insert _ _).trans (subset_insert _ _)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
