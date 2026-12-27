import Mettapedia.Combinatorics.WitnessRigidity.CutChainNull

/-!
# Adding cut ranks along a chain of blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

theorem step (h : Represents F c a) (d : Disjoint b s) (e : Excludes F b) :
    width F (b ∪ s) + finrank K (partialSpace a s) ≤ finrank K (partialSpace a (b ∪ s)) := by
  have p := split (readout c a (b ∪ s)) (partialSpace a (b ∪ s))
  rw [image_eq h] at p
  exact (Nat.add_le_add_left (transfer (local_step h d e)) _).trans_eq p

theorem grow (h : Represents F c a) {u : Finset I} (d : s ⊆ u) (e : Excludes F (u \ s)) :
    width F u + finrank K (partialSpace a s) ≤ finrank K (partialSpace a u) := by
  have r := step h sdiff_disjoint e
  have t : u \ s ∪ s = u := by ext; simp; grind
  rw [t] at r
  exact r

theorem chain (h : Represents F c a) (C : ℕ → Finset I) (m : ℕ)
    (inc : ∀ i < m, C i ⊆ C (i+1)) (exc : ∀ i < m, Excludes F (C (i+1) \ C i)) :
    ∑ i ∈ range (m+1), width F (C i) ≤ finrank K (partialSpace a (C m)) := by
  induction m with
  | zero => simpa using initial h (C 0)
  | succ m ih =>
    rw [sum_range_succ,add_comm]
    have a1 := ih (fun i p => inc i (by omega)) (fun i p => exc i (by omega))
    exact (Nat.add_le_add_left a1 _).trans (grow h (inc m (Nat.lt_succ_self m)) (exc m (Nat.lt_succ_self m)))

theorem lower (h : Represents F c a) (C : ℕ → Finset I) (m : ℕ)
    (inc : ∀ i < m, C i ⊆ C (i+1)) (exc : ∀ i < m, Excludes F (C (i+1) \ C i)) :
    ∑ i ∈ range (m+1), width F (C i) ≤ Fintype.card T := by
  have e := (partialSpace a (C m)).finrank_le
  rw [finrank_pi] at e
  exact (chain h C m inc exc).trans e

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
