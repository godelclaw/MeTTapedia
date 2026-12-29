import Mettapedia.Combinatorics.WitnessRigidity.ReplicationCuts

/-!
# A monotone clock that advances only at first probes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Replication
open Finset CrossRead CrossMass SkipTrace SkipProgram
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {x y : Bits I} {s q : Q}
variable {t u v k b i j : ℕ}

def count (M : Machine I Q) (x : Bits I) (t : ℕ) :=
  (SkipProgram.read M x M.start t).card

theorem count_mono (M : Machine I Q) (x : Bits I) : Monotone (count M x) :=
  fun _ _ h => card_le_card (read_mono M x M.start h)

theorem count_step (M : Machine I Q) (x : Bits I) (t : ℕ) :
    count M x (t+1) ≤ count M x t + 1 := by
  unfold count
  rw [split_read]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((SkipProgram.read_le ..).trans (probes_le ..)) _)

theorem frontier_exists (M : Machine I Q) (x : Bits I) (t u : ℕ) :
    ∃ j, j = t ∨ u ≤ count M x j := ⟨t,Or.inl rfl⟩

def frontier (M : Machine I Q) (x : Bits I) (t u : ℕ) :=
  Nat.find (frontier_exists M x t u)

theorem frontier_mono (M : Machine I Q) (x : Bits I) (t : ℕ) :
    Monotone (frontier M x t) := by
  intro u v huv
  apply Nat.find_min'
  exact (Nat.find_spec (frontier_exists M x t v)).imp id (fun h => huv.trans h)

theorem frontier_le (M : Machine I Q) (x : Bits I) (t u : ℕ) :
    frontier M x t u ≤ t :=
  Nat.find_min' (frontier_exists M x t u) (Or.inl rfl)

theorem frontier_count (M : Machine I Q) (x : Bits I) (t u : ℕ) :
    count M x (frontier M x t u) = min u (count M x t) := by
  apply le_antisymm
  · refine le_min ?_ (count_mono M x (frontier_le M x t u))
    cases he : frontier M x t u with
    | zero => simp [count,SkipProgram.read]
    | succ j =>
      have hl := Nat.find_min (frontier_exists M x t u)
        (show j < frontier M x t u from he.symm ▸ Nat.lt_succ_self j)
      have hu : count M x j < u := lt_of_not_ge (fun h => hl (Or.inr h))
      exact (count_step M x j).trans hu
  · have hh : frontier M x t u = t ∨ u ≤ count M x (frontier M x t u) :=
      Nat.find_spec (frontier_exists M x t u)
    exact hh.elim (fun h => h.symm ▸ min_le_right _ _) (fun h => (min_le_left _ _).trans h)

def clock (M : Machine I Q) (x : Bits I) (t k j : ℕ) :=
  frontier M x t (j*k)

theorem clock_step (M : Machine I Q) (x : Bits I) (t k j : ℕ) :
    count M x (clock M x t k (j+1)) ≤ count M x (clock M x t k j) + k := by
  simp only [clock,frontier_count,Nat.succ_mul]
  omega

theorem clock_cuts [Fintype I] (M : Machine I Q) (x : Bits I) (t : ℕ)
    (hb : Fintype.card I < b*k) : Cuts (clock M x t k) b t := by
  constructor
  · exact Nat.eq_zero_of_le_zero (Nat.find_min' (frontier_exists M x t (0*k))
      (Or.inr (by simp)))
  · intro i j h
    exact frontier_mono M x t (Nat.mul_le_mul_right k h)
  · apply (Nat.find_spec (frontier_exists M x t (b*k))).resolve_right
    exact fun h => (not_le_of_gt hb) (h.trans (card_le_univ _))

end

end Mettapedia.Combinatorics.WitnessRigidity.Replication
