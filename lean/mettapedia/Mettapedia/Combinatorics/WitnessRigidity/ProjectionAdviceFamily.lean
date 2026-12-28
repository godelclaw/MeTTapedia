import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceBundle
import Mettapedia.Combinatorics.WitnessRigidity.AdviceDiagonalTail

/-!
# Two distinct asymptotic tests for defeating a countable catalogue
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

open AdviceDiagonal

variable {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, Nonempty (X n)] [∀ n, DecidableEq (Y n)]
  {R : ∀ n, X n → Finset (Y n)} {d : ∀ n, Y n → ℝ}

instance (I : Type*) : Nonempty (Response I) := ⟨maj ∅⟩

def Good (R : ∀ n, X n → Finset (Y n)) (d : ∀ n, Y n → ℝ) (n : ℕ) :=
  Hits (R n) (d n)

omit [∀ n, Nonempty (X n)] in
theorem finite_test (n k : ℕ) :
    Cover (Good R d) n k ↔ Supply (R n) (d n) k := bundle_iff

theorem often : Often (Good R d) ↔
    ∀ N, ∃ n ≥ N, ∃ s : Finset (X n),
      (∑ a ∈ s.biUnion (R n), capacity (X n) (d n a)) < s.card := by
  rw [often_iff]
  simp only [finite_test,Supply,one_mul,not_forall,not_le]

theorem tail : Tail (Good R d) ↔
    ∀ k, ∃ N, ∀ n ≥ N, ∃ s : Finset (X n),
      k * (∑ a ∈ s.biUnion (R n), capacity (X n) (d n a)) < s.card := by
  rw [tail_iff]
  simp only [finite_test,Supply,not_forall,not_le]

variable [∀ n, Fintype (Y n)] {δ : ℕ → ℝ}

def uniformTest (X Y : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] (δ : ℕ → ℝ) :=
  Good (fun n (_ : X n) => (univ : Finset (Y n))) (fun n _ => δ n)

theorem sparse : Often (uniformTest X Y δ) ↔
    ∀ N, ∃ n ≥ N, Fintype.card (Y n) * capacity (X n) (δ n) < Fintype.card (X n) := by
  rw [often_iff]
  simp only [uniformTest,finite_test,unrestricted,one_mul,not_le]

theorem persistent : Tail (uniformTest X Y δ) ↔
    ∀ k, ∃ N, ∀ n ≥ N,
      k * (Fintype.card (Y n) * capacity (X n) (δ n)) < Fintype.card (X n) := by
  rw [tail_iff]
  simp only [uniformTest,finite_test,unrestricted,not_le]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
