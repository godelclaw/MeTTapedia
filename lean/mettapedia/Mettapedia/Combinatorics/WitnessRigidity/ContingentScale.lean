import Mettapedia.Combinatorics.WitnessRigidity.ContingentHorizon

/-!
# An ordinal characterization of exact action costs

Only the order of the assigned values matters. Several populations can
share one value. A decreasing move and a matching obstruction to skipping
levels determine the entire time scale.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent

open Finset
variable {I B : Type*} [LinearOrder B]

noncomputable def levels (F : Finset I) (f : I → B) (i : I) :=
  ((F.image f).filter (· ≤ f i))

noncomputable def rank (F : Finset I) (f : I → B) (i : I) :=
  (levels F f i).card

variable {F : Finset I} {f : I → B} {i j : I}

theorem rank_pos (f : I → B) (hi : i ∈ F) : 0 < rank F f i :=
  card_pos.mpr ⟨f i,mem_filter.mpr ⟨mem_image_of_mem _ hi,le_rfl⟩⟩

theorem rank_mono (F : Finset I) (h : f i ≤ f j) : rank F f i ≤ rank F f j := by
  apply card_le_card
  intro b hb
  obtain ⟨bF,le⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨bF,le.trans h⟩

theorem rank_lt (hj : j ∈ F) (h : f i < f j) : rank F f i < rank F f j := by
  apply card_lt_card
  constructor
  · intro b hb
    obtain ⟨bF,le⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨bF,le.trans h.le⟩
  · intro sub
    have in' : f j ∈ levels F f j := mem_filter.mpr ⟨mem_image_of_mem _ hj,le_rfl⟩
    exact h.not_ge (mem_filter.mp (sub in')).2

theorem rank_bound (F : Finset I) (f : I → B) (i : I) : rank F f i ≤ F.card :=
  (card_filter_le _ _).trans card_image_le

theorem rank_top (inj : Function.Injective f) (last : ∀ j ∈ F, f j ≤ f i) :
    rank F f i = F.card := by
  unfold rank levels
  rw [filter_eq_self.mpr,card_image_of_injective _ inj]
  rintro _ hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact last _ hj

theorem rank_succ {n : ℕ} (hi : i ∈ F)
    (below : ∀ j ∈ F, f j < f i → rank F f j ≤ n) : rank F f i ≤ n+1 := by
  let T := (levels F f i).erase (f i)
  have size : T.card ≤ n := by
    by_cases ne : T.Nonempty
    · obtain ⟨b,hb,top⟩ := exists_max_image T id ne
      obtain ⟨diff,bF,le⟩ := (show b ≠ f i ∧ b ∈ F.image f ∧ b ≤ f i by
        simpa [T,levels] using hb)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp bF
      refine le_trans (card_le_card ?_) (below j hj (lt_of_le_of_ne le diff))
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp ha).2).1,top _ ha⟩
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have in' : f i ∈ levels F f i := mem_filter.mpr ⟨mem_image_of_mem _ hi,le_rfl⟩
  exact (card_erase_add_one in').symm.le.trans (Nat.succ_le_succ size)

namespace System
variable {X A O W : Type*} {M : System X A O W} {view : I → Set X}

/-- A local certificate of exact costs. Both inequalities allow subsumption
by set inclusion. Earlier values must be defended against every enabled
action, including one that a proposed strategy never takes. -/
structure Scale (M : System X A O W) (F : Finset I) (view : I → Set X) (f : I → B) : Prop where
  unfinished : ∀ i ∈ F, ¬ M.wins (view i) 0
  decrease : ∀ i ∈ F, ∃ a, (∀ x ∈ view i, M.enabled x a) ∧ ∀ o,
    M.wins (M.post (view i) a o) 0 ∨
    ∃ j ∈ F, f j < f i ∧ M.post (view i) a o ⊆ view j
  delay : ∀ i ∈ F, ∀ j ∈ F, f j < f i → ∀ a, (∀ x ∈ view i, M.enabled x a) →
    ∃ k ∈ F, f j ≤ f k ∧ ∃ o, view k ⊆ M.post (view i) a o

theorem Scale.exact_time (v : M.Scale F view f) (hi : i ∈ F) (n : ℕ) :
    M.wins (view i) n ↔ rank F f i ≤ n := by
  induction n generalizing i with
  | zero => exact iff_of_false (v.unfinished _ hi) (rank_pos f hi).not_ge
  | succ n ih =>
    rw [M.succ]
    constructor
    · rintro (done | ⟨a,ok,next⟩)
      · exact (v.unfinished _ hi done).elim
      apply rank_succ hi
      intro j hj lt
      obtain ⟨k,hk,le,o,sub⟩ := v.delay _ hi _ hj lt a ok
      exact (rank_mono F le).trans ((ih hk).mp (M.wins_down sub (next o)))
    · intro le
      obtain ⟨a,ok,next⟩ := v.decrease _ hi
      refine .inr ⟨a,ok,fun o => ?_⟩
      rcases next o with done | ⟨j,hj,lt,sub⟩
      · exact M.extend _ (Nat.zero_le _) done
      exact M.wins_down sub ((ih hj).mpr (Nat.le_of_lt_succ ((rank_lt hi lt).trans_le le)))

end System
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
