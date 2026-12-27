import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthNormalize

/-!
# Every spanning selection distinguishes the rows and zero
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a J K} {c : Fin a → J}

def extended (B : Table a J K) : Fin (a+1) → J → K := Fin.cons 0 (fun i => B i)

theorem separates (live : minors B c ≠ 0) {i j : Fin (a+1)}
    (eq : ∀ l, extended B i (c l) = extended B j (c l)) : i = j := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact (live (det_eq_zero_of_row_eq_zero j (fun l => (eq l).symm))).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (live (det_eq_zero_of_row_eq_zero i (fun l => eq l))).elim
    | succ j =>
      by_contra ne
      exact live (det_zero_of_row_eq (fun h => ne (congrArg Fin.succ h))
        (funext fun l => eq l))

theorem Spans.separates (h : Spans B r) {s : Finset J} (size : r ≤ s.card)
    {i j : Fin (a+1)} (eq : ∀ x ∈ s, extended B i x = extended B j x) : i = j := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card s by simpa)
  obtain ⟨l,_,live⟩ := h (fun k => (e k).val) (Subtype.val_injective.comp e.injective)
  exact ArrayWidth.separates live (fun k => eq _ (e (l k)).property)

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
