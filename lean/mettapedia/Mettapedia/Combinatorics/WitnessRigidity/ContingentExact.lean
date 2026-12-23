import Mettapedia.Combinatorics.WitnessRigidity.ContingentColex
import Mettapedia.Combinatorics.WitnessRigidity.ContingentScale

/-!
# An exact law for all observation covers simultaneously

On the fixed countdown transitions, an unfinished population costs its
one-based position among all feasible populations in colex order.
The worst case is the number of distinct nonempty faces. The observer
need not be a partition and can have infinitely many reports.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open _root_.Colex Finset
variable {I C : Type*} [LinearOrder I] [Fintype I] {r : I → C → Prop}

theorem scale (total : ∀ i, ∃ c, r i c) :
    (game r).Scale (faces r) states toColex where
  unfinished _ hs := unfinished (mem_faces.mp hs).1 r
  decrease s hs := by
    have ne := (mem_faces.mp hs).1
    refine ⟨s.min' ne,fun _ _ => enabled total _ _,fun o => ?_⟩
    exact (decrease r ne o).imp_right fun ⟨t,ht,lt,e⟩ => ⟨t,ht,lt,e.subset⟩
  delay _ hs _ ht lt a _ := by
    obtain ⟨u,hu,le,c,sub⟩ := delay hs ht lt a
    exact ⟨u,hu,le,some c,sub⟩

/-- Count each earlier feasible population exactly once. -/
theorem time (total : ∀ i, ∃ c, r i c) {s : Finset I} (hs : s ∈ faces r) (n : ℕ) :
    (game r).wins (states s) n ↔ rank (faces r) toColex s ≤ n :=
  (scale total).exact_time hs n

/-- Even when the observer can make arbitrary choices among compatible
reports, the single system attains the full cover bound. -/
theorem worst (total : ∀ i, ∃ c, r i c) (n : ℕ) :
    (∀ s ∈ faces r, (game r).wins (states s) n) ↔ (faces r).card ≤ n := by
  constructor
  · intro all
    by_cases ne : (faces r).Nonempty
    · obtain ⟨s,hs,last⟩ := exists_max_image _ toColex ne
      have h := (time total hs n).mp (all s hs)
      rwa [rank_top toColex.injective last] at h
    · simp [not_nonempty_iff_eq_empty.mp ne]
  · intro le s hs
    apply (time total hs n).mpr
    exact (rank_bound ..).trans le

/-- Disjoint sensors charge one less than a power of two per cell. -/
theorem partition [Fintype C] [DecidableEq C] (f : I → C) (n : ℕ) :
    (∀ s ∈ faces (reports f), (game (reports f)).wins (states s) n) ↔
      ∑ c : C, (2 ^ (univ.filter (fun i => f i = c)).card - 1) ≤ n := by
  rw [worst (r := reports f) (fun i => ⟨f i,rfl⟩),count_reports]

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
