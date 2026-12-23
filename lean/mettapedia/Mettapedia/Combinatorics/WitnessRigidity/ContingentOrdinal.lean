import Mettapedia.Combinatorics.WitnessRigidity.ContingentScale

/-!
# The cost order determines the metric

In a closed catalogue of unfinished populations that each admit a finite
strategy, the weak order of winning times already determines the exact
times. This also proves necessity of the local scale certificate.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
open Finset
variable {X A O W I B : Type*} [LinearOrder B]
  {M : System X A O W} {F : Finset I} {view : I → Set X} {f : I → B}

theorem first_exists {p : Set X} (no : ¬ M.wins p 0) {n : ℕ} (yes : M.wins p n) :
    ∃ k, M.first p k := by
  induction n with
  | zero => exact (no yes).elim
  | succ n ih =>
    by_cases earlier : M.wins p n
    · exact ih earlier
    exact ⟨n,yes,earlier⟩

/-- Smaller means no harder at any deadline. -/
def represents (M : System X A O W) (F : Finset I) (view : I → Set X) (f : I → B) :=
  ∀ i ∈ F, ∀ j ∈ F, f i ≤ f j ↔ ∀ n, M.wins (view j) n → M.wins (view i) n

theorem Scale.represents (v : M.Scale F view f) : M.represents F view f := by
  intro i hi j hj
  constructor
  · intro le n win
    exact (v.exact_time hi n).mpr ((rank_mono _ le).trans ((v.exact_time hj n).mp win))
  · intro cheaper
    have le := (v.exact_time hi _).mp (cheaper _ ((v.exact_time hj _).mpr le_rfl))
    exact le_of_not_gt fun lt => (rank_lt hi lt).not_ge le

theorem represents.strict (rep : M.represents F view f) {i j : I} (hi : i ∈ F) (hj : j ∈ F)
    {n : ℕ} (first : M.first (view j) n) : f i < f j ↔ M.wins (view i) n := by
  rw [← not_le,rep j hj i hi]
  constructor
  · intro bad
    by_contra no
    apply bad
    intro k win
    rcases le_or_gt k n with le | lt
    · exact (no (M.extend _ le win)).elim
    exact M.extend _ lt first.1
  · exact fun win all => first.2 (all n win)

theorem scale_iff (unfinished : ∀ i ∈ F, ¬ M.wins (view i) 0)
    (finite : ∀ i ∈ F, ∃ n, M.wins (view i) n)
    (closed : ∀ i ∈ F, ∀ a o, M.wins (M.post (view i) a o) 0 ∨
      ∃ j ∈ F, M.post (view i) a o = view j) :
    M.Scale F view f ↔ M.represents F view f := by
  refine ⟨Scale.represents,fun rep => ⟨unfinished,?_,?_⟩⟩
  · intro i hi
    obtain ⟨_,yes⟩ := finite i hi
    obtain ⟨n,exact_i⟩ := first_exists (unfinished i hi) yes
    obtain ⟨a,ok,next⟩ := ((M.succ ..).mp exact_i.1).resolve_left exact_i.blocks
    refine ⟨a,ok,fun o => ?_⟩
    rcases closed _ hi a o with done | ⟨j,hj,e⟩
    · exact .inl done
    have child := next o
    rw [e] at child
    exact .inr ⟨j,hj,(rep.strict hj hi exact_i).mpr child,e.subset⟩
  · intro i hi j hj lt a ok
    obtain ⟨_,yes⟩ := finite j hj
    obtain ⟨n,exact_j⟩ := first_exists (unfinished j hj) yes
    have bad : ¬ ∀ o, M.wins (M.post (view i) a o) n := by
      intro all
      have win := (M.succ _ n).mpr (.inr ⟨a,ok,all⟩)
      have le := (rep i hi j hj).mpr (by
        intro k hk
        rcases le_or_gt k n with low | high
        · exact (exact_j.2 (M.extend _ low hk)).elim
        exact M.extend _ high win)
      exact lt.not_ge le
    obtain ⟨o,no⟩ := not_forall.mp bad
    rcases closed _ hi a o with done | ⟨k,hk,e⟩
    · exact (no (M.extend _ (Nat.zero_le _) done)).elim
    rw [e] at no
    exact ⟨k,hk,le_of_not_gt fun l => no ((rep.strict hk hj exact_j).mp l),o,e.symm.subset⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
