import Mettapedia.Combinatorics.WitnessRigidity.ControllerLast

/-!
# An exacting memory requirement independent of elapsed time

For each report cell, count just the controller states issuing actions
inside it. At least half the subsets of a nonempty cell are needed.
States charged to different cells cannot overlap.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Function
variable {M I C : Type*} [LinearOrder I] [Fintype I] {u v : Finset I} {m : M}
  (f : M → M) (act : M → I)

omit [Fintype I] in
theorem visits_sub (sub : v ⊆ u) (x : M) (n : ℕ) :
    visits f (fun m => act m ∈ v) x n ≤ visits f (fun m => act m ∈ u) x n := by
  apply sum_le_sum
  intro i _
  split_ifs with h g g
  · exact le_rfl
  · exact (g (sub h)).elim
  · exact Nat.zero_le _
  exact le_rfl

variable [Fintype M]

theorem cell_bound (ne : u.Nonempty) (ends : ∃ n, run f act u u m n = ∅) :
    2 ^ (u.card - 1) ≤ (univ.filter (fun x => act x ∈ u)).card := by
  let a := u.max' ne
  have ha : a ∈ u := max'_mem _ _
  obtain ⟨j,k,hit,left,right,away⟩ := final_visit f act ne ends
  have first := (full_cost f act left).trans (visits_sub f act (erase_subset a u) _ _)
  have last := (full_cost f act right).trans (visits_sub f act (erase_subset a u) _ _)
  rw [card_erase_of_mem ha] at first last
  apply memory_bound f _ m j
  · rw [visits_succ,hit,show (if a ∈ u then (1:ℕ) else 0) = 1 by simp [ha]]
    omega
  · rintro (_|l) pos cycle
    · omega
    have le : k ≤ l := by
      by_contra! short
      apply away l short
      rw [← iterate_succ_apply,cycle,hit]
    have count := last.trans (visits_mono f _ _ le)
    rw [visits_cons,hit,show (if a ∈ u then (1:ℕ) else 0) = 1 by simp [ha]]
    omega

variable [Fintype C] [DecidableEq C]

def cellMemory (n : ℕ) := if n = 0 then 0 else 2 ^ (n-1)

def memory (o : I → C) := ∑ c : C, cellMemory (fibre o c).card

/-- Each starting cell can choose its own initial controller state
and deadline. The transition table is shared. -/
theorem memory_lower {o : I → C} (K : Controller M I C)
    (ok : ∀ c, (fibre o c).Nonempty → ∃ m n, clears o K (fibre o c) m n) :
    memory o ≤ Fintype.card M := by
  have eq : Fintype.card M = ∑ c : C, (univ.filter (fun m => o (K.act m) = c)).card := by
    rw [← card_univ]
    apply card_eq_sum_card_fiberwise
    exact fun _ _ => mem_univ _
  rw [eq]
  apply sum_le_sum
  intro c _
  by_cases ne : (fibre o c).Nonempty
  · obtain ⟨x,n,h⟩ := ok c ne
    have le := cell_bound (fun m => K.next m c) K.act (m := x) ne ⟨n,clears_run c h⟩
    simpa [cellMemory,ne.ne_empty] using le
  simp [cellMemory,not_nonempty_iff_eq_empty.mp ne]

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
