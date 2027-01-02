module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-!
# Deeds that rest on what their planner had read

Several thinkers share topics, each with the entries made under it, counted. A deed names what it
rests on, each topic with the count its planner had read, and which topics it writes to. It is
done when nothing it rests on has moved since, and what it writes is counted in the same step.
Otherwise it is given back, for its planner to look again. Nobody is locked out, nobody is waited
for, and the rule never asks who planned the deed.

This module says what such a rule guarantees for any number of planners, topics and deeds, and
where it guarantees nothing. `Core.AtomicSnapshotTransaction` treats one step on a state with a
single revision; here a deed names only what it depends on, so deeds that have nothing to do with
each other do not hold each other up.

## What it guarantees

* `perform_of_stands`, `perform_of_not_stands`: a deed done rests on the present, and one that is
  given back leaves no trace.
* `done_le_one`: of all the deeds that rest on the same count of a topic and write to it, at most
  one is ever done, in whatever order they come and whatever else is done between them. So a right
  that can be used once is a topic that a deed rests on and writes to.
* `not_stands_run`: once a topic that a deed rests on has moved on, the deed is never done, however
  long one waits. So a request that can be cancelled is a topic too: the cancellation writes to
  it, and what was planned before is over.
* `first_done`: whoever comes first and planned on the present gets on.
* `someone_wrote`: when a deed that was planned on the present falls, a deed that writes to a topic
  it rests on was done in between. So planners can hold each other up only by writing. Whether that
  gets anybody on depends on what is written: see `Controls.talk_stalls`.
* `done_by`, `run_by`: names do not matter. With others in the planners' places the same deeds are
  done.
* `stands_after_apart`, `apart_comm`: a deed that writes to nothing on which another rests does not
  hold that other one up. If neither writes to what the other rests on, both are done, and their
  order changes nothing.

## What a turn adds

News that changes nothing a deed rests on may be worth a second look all the same: somebody spoke,
or began to use what the deed is about to change. Let news of each kind give decisions of a
planner back only so often until one is done.

* `le_of_turns`: if that is `c` times for all kinds together, then of any `m` decisions that are
  not given back for a change at least `(m - c) / (c + 1)` are done, whatever the others do and
  however quick they are.
* `le_of_falls`: the same for the rule that tells at each fall all that may still be told.

## What the rule without turns does not guarantee

* `Controls.slow_never_done`: a planner that is always slower than another falls every time. The
  rule itself gives nobody a turn.
* `Controls.talk_stalls`: if all work rests on having read what others say, two planners that
  only tell each other to go first never get to work, though each deed that falls does so because
  another was done.
* `Controls.renewed_stalls`: nor does a count help that others can set back. If each word lets the
  speaker's next use of a file count as new again, one that speaks and looks at the file during
  each decision holds the planner up for ever, and nobody has got on.
* `Controls.blind_loses`: a deed that names nothing it rests on is always done. Two that read a
  count of zero and each enter one more then leave the reader believing in one. The rule protects
  only what a deed says it rests on.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.Deeds

variable {Who Topic : Type*} [DecidableEq Topic]

/-- What a planner wants done: `basis` names the topics it rests on, each with the count that was
read, and `writes` the topics under which it makes an entry. -/
structure Deed (Who Topic : Type*) where
  /-- Who planned it. The rule never looks at this. -/
  who : Who
  /-- What it rests on: topics, each with the count its planner had read. -/
  basis : List (Topic × ℕ)
  /-- The topics under which it makes an entry. -/
  writes : List Topic

/-- How many entries each topic has. -/
abbrev Room (Topic : Type*) := Topic → ℕ

/-- Nothing that the deed rests on has moved. -/
def Stands (r : Room Topic) (d : Deed Who Topic) : Prop :=
  ∀ p ∈ d.basis, r p.1 = p.2

instance (r : Room Topic) (d : Deed Who Topic) : Decidable (Stands r d) :=
  inferInstanceAs (Decidable (∀ p ∈ d.basis, r p.1 = p.2))

/-- The room after the entries of a deed. -/
def enter (r : Room Topic) (d : Deed Who Topic) : Room Topic :=
  fun t => r t + d.writes.count t

/-- The deed is done if what it rests on stands, and otherwise given back. -/
def perform (r : Room Topic) (d : Deed Who Topic) : Room Topic :=
  if Stands r d then enter r d else r

theorem perform_of_stands {r : Room Topic} {d : Deed Who Topic} (h : Stands r d) :
    perform r d = enter r d := ite_eq_left h

/-- A deed that is given back leaves no trace. -/
theorem perform_of_not_stands {r : Room Topic} {d : Deed Who Topic} (h : ¬ Stands r d) :
    perform r d = r := ite_eq_right h

/-- The room after several deeds, one after the other. -/
def run (r : Room Topic) : List (Deed Who Topic) → Room Topic
  | [] => r
  | d :: ds => run (perform r d) ds

/-- The deeds that are done when they come one after the other. -/
def done (r : Room Topic) : List (Deed Who Topic) → List (Deed Who Topic)
  | [] => []
  | d :: ds => if Stands r d then d :: done (perform r d) ds else done (perform r d) ds

theorem done_append (r : Room Topic) (ds es : List (Deed Who Topic)) :
    done r (ds ++ es) = done r ds ++ done (run r ds) es := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, done, run, ih]
    split_ifs <;> rfl

theorem run_append (r : Room Topic) (ds es : List (Deed Who Topic)) :
    run r (ds ++ es) = run (run r ds) es := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, run, ih]

/-! ## Counts only grow -/

theorem le_perform (r : Room Topic) (d : Deed Who Topic) (t : Topic) : r t ≤ perform r d t := by
  unfold perform
  split
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem le_run (r : Room Topic) (ds : List (Deed Who Topic)) (t : Topic) : r t ≤ run r ds t := by
  induction ds generalizing r with
  | nil => exact le_rfl
  | cons d ds ih => exact (le_perform r d t).trans (ih _)

theorem lt_perform {r : Room Topic} {d : Deed Who Topic} (h : Stands r d) {t : Topic}
    (ht : t ∈ d.writes) : r t < perform r d t := by
  rw [perform_of_stands h]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.2 ht)

/-- Once a topic that a deed rests on has moved on, the deed is never done. -/
theorem not_stands_run {r : Room Topic} {d : Deed Who Topic} {p : Topic × ℕ} (hp : p ∈ d.basis)
    (moved : p.2 < r p.1) (ds : List (Deed Who Topic)) : ¬ Stands (run r ds) d :=
  fun h => (moved.trans_le (le_run r ds p.1)).ne' (h p hp)

/-! ## A right that can be used once -/

/-- The deed rests on count `n` of topic `t` and writes to it. -/
def Takes (t : Topic) (n : ℕ) (d : Deed Who Topic) : Prop := (t, n) ∈ d.basis ∧ t ∈ d.writes

instance (t : Topic) (n : ℕ) (d : Deed Who Topic) : Decidable (Takes t n d) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem done_takes_eq_nil {r : Room Topic} {t : Topic} {n : ℕ} (h : n < r t)
    (ds : List (Deed Who Topic)) : (done r ds).filter (fun d => Takes t n d) = [] := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    have next := ih (h.trans_le (le_perform r d t))
    unfold done
    split
    · next hs =>
      rw [List.filter_cons_of_neg, next]
      simp only [decide_eq_true_eq]
      exact fun taken => h.ne' (hs _ taken.1)
    · exact next

/-- Of the deeds that rest on the same count of a topic and write to it at most one is done, in
every order and whatever else happens between them. -/
theorem done_le_one (r : Room Topic) (t : Topic) (n : ℕ) (ds : List (Deed Who Topic)) :
    ((done r ds).filter fun d => Takes t n d).length ≤ 1 := by
  induction ds generalizing r with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    unfold done
    split
    · next hs =>
      by_cases taken : Takes t n d
      · have after : n < perform r d t := (hs _ taken.1).symm.trans_lt (lt_perform hs taken.2)
        rw [List.filter_cons_of_pos (by simpa using taken), done_takes_eq_nil after]
        exact le_rfl
      · rw [List.filter_cons_of_neg (by simpa using taken)]
        exact ih _
    · exact ih _

/-- Whoever comes first and planned on the present gets on. -/
theorem first_done {r : Room Topic} {d : Deed Who Topic} (h : Stands r d)
    (ds : List (Deed Who Topic)) : (done r (d :: ds)).head? = some d := by
  unfold done
  rw [ite_eq_left h]
  rfl

/-! ## Who falls falls to a deed that was done -/

theorem exists_done_of_moved {r : Room Topic} {t : Topic} {ds : List (Deed Who Topic)}
    (h : run r ds t ≠ r t) : ∃ d ∈ done r ds, t ∈ d.writes := by
  induction ds generalizing r with
  | nil => exact absurd rfl h
  | cons d ds ih =>
    by_cases later : run (perform r d) ds t = perform r d t
    · have now : perform r d t ≠ r t := fun same => h (later.trans same)
      by_cases hs : Stands r d
      · refine ⟨d, by unfold done; rw [ite_eq_left hs]; exact List.mem_cons_self, ?_⟩
        by_contra absent
        apply now
        rw [perform_of_stands hs]
        exact (congrArg (r t + ·) (List.count_eq_zero.2 absent)).trans (Nat.add_zero _)
      · exact absurd (congrFun (perform_of_not_stands hs) t) now
    · obtain ⟨e, he, ht⟩ := ih later
      refine ⟨e, ?_, ht⟩
      unfold done
      split
      · exact List.mem_cons_of_mem _ he
      · exact he

/-- A deed that stood when it was planned and falls when its turn comes was overtaken: a deed that
writes to a topic it rests on was done in between. -/
theorem someone_wrote {r : Room Topic} {d : Deed Who Topic} (planned : Stands r d)
    {ds : List (Deed Who Topic)} (falls : ¬ Stands (run r ds) d) :
    ∃ e ∈ done r ds, ∃ p ∈ d.basis, p.1 ∈ e.writes := by
  unfold Stands at falls
  push Not at falls
  obtain ⟨p, hp, moved⟩ := falls
  obtain ⟨e, he, ht⟩ := exists_done_of_moved (r := r) (t := p.1) (ds := ds)
    (fun same => moved (same.trans (planned p hp)))
  exact ⟨e, he, p, hp, ht⟩

/-! ## Nobody is asked for a name -/

/-- The same deed, planned by somebody else. -/
def Deed.by {Who' : Type*} (f : Who → Who') (d : Deed Who Topic) : Deed Who' Topic :=
  ⟨f d.who, d.basis, d.writes⟩

/-- Names do not matter: with others in their place the same deeds are done. -/
theorem done_by {Who' : Type*} (f : Who → Who') (r : Room Topic) (ds : List (Deed Who Topic)) :
    done r (ds.map (Deed.by f)) = (done r ds).map (Deed.by f) := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    have same : perform r (d.by f) = perform r d := rfl
    have iff : Stands r (d.by f) ↔ Stands r d := Iff.rfl
    simp only [List.map_cons, done, same, ih, iff]
    split <;> rfl

theorem run_by {Who' : Type*} (f : Who → Who') (r : Room Topic) (ds : List (Deed Who Topic)) :
    run r (ds.map (Deed.by f)) = run r ds := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => exact ih _

/-! ## What does not touch does not hold up -/

/-- A deed that writes to nothing on which another rests does not hold it up. -/
theorem stands_after_apart {r : Room Topic} {d e : Deed Who Topic} (h : Stands r d)
    (apart : ∀ p ∈ d.basis, p.1 ∉ e.writes) : Stands (perform r e) d := by
  intro p hp
  by_cases he : Stands r e
  · rw [perform_of_stands he]
    exact (congrArg (r p.1 + ·) (List.count_eq_zero.2 (apart p hp))).trans (h p hp)
  · rw [perform_of_not_stands he]
    exact h p hp

/-- Two deeds that both stand, neither of which writes to what the other rests on, are both done,
and in either order the room is the same. -/
theorem apart_comm {r : Room Topic} {d e : Deed Who Topic} (hd : Stands r d) (he : Stands r e)
    (de : ∀ p ∈ d.basis, p.1 ∉ e.writes) (ed : ∀ p ∈ e.basis, p.1 ∉ d.writes) :
    run r [d, e] = run r [e, d] := by
  have he' : Stands (perform r d) e := stands_after_apart he ed
  have hd' : Stands (perform r e) d := stands_after_apart hd de
  funext t
  simp only [run]
  rw [perform_of_stands he', perform_of_stands hd', perform_of_stands hd, perform_of_stands he]
  simp only [enter]
  omega

/-! ## A turn after so many falls -/

section Turns

variable {Kind : Type*} [Fintype Kind]

/-- A planner's decisions, each of which is done or given back. News of kind `k` has given back
`told n k` of them since the last that was done, before decision `n`: never more than `most k`, and
one more each time that a decision is given back without a change. Then all but a fixed share of
the decisions are done or were given back for a change. -/
theorem le_of_turns {most : Kind → ℕ} {done change : ℕ → Prop} [DecidablePred done]
    [DecidablePred change] {told : ℕ → Kind → ℕ} (within : ∀ n, told n ≤ most)
    (kept : ∀ n, ¬ done n → told n ≤ told (n + 1))
    (counted : ∀ n, ¬ done n → ¬ change n → told n < told (n + 1)) (m : ℕ) :
    m ≤ (∑ k, most k + 1) * ((Finset.range m).filter done).card +
      ((Finset.range m).filter change).card + ∑ k, most k := by
  have most_of : ∀ n, ∑ k, told n k ≤ ∑ k, most k := fun n =>
    Finset.sum_le_sum fun k _ => within n k
  -- What was told since the last decision that was done pays for those given back since.
  suffices strong : m ≤ (∑ k, most k + 1) * ((Finset.range m).filter done).card +
      ((Finset.range m).filter change).card + ∑ k, told m k from
    strong.trans (Nat.add_le_add_left (most_of m) _)
  induction m with
  | zero => simp
  | succ m ih =>
    have fresh : ∀ p : ℕ → Prop, ∀ [DecidablePred p], m ∉ (Finset.range m).filter p := by simp
    have more : ((Finset.range m).filter change).card ≤
        ((Finset.range (m + 1)).filter change).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ m)))
    by_cases d : done m
    · have one : ((Finset.range (m + 1)).filter done).card =
          ((Finset.range m).filter done).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left d,
          Finset.card_insert_of_notMem (fresh _)]
      rw [one, Nat.mul_add, Nat.mul_one]
      have := most_of m
      omega
    · have same : ((Finset.range (m + 1)).filter done).card =
          ((Finset.range m).filter done).card := by
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right d]
      rw [same]
      by_cases c : change m
      · have one : ((Finset.range (m + 1)).filter change).card =
            ((Finset.range m).filter change).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left c,
            Finset.card_insert_of_notMem (fresh _)]
        have : ∑ k, told m k ≤ ∑ k, told (m + 1) k := Finset.sum_le_sum fun k _ => kept m d k
        omega
      · obtain ⟨le, k, lt⟩ := Pi.lt_def.mp (counted m d c)
        have : ∑ k, told m k < ∑ k, told (m + 1) k :=
          Finset.sum_lt_sum (fun k _ => le k) ⟨k, Finset.mem_univ k, lt⟩
        omega

variable (most : Kind → ℕ) (change : ℕ → Prop) [DecidablePred change]
  (news : ℕ → Kind → Prop) [∀ n k, Decidable (news n k)]

/-- How often news of each kind gave decisions back since one was done, before decision `n`. All
that is new and may still give back does so at once. -/
def told : ℕ → Kind → ℕ
  | 0 => 0
  | n + 1 =>
    if change n ∨ ∃ k, news n k ∧ told n k < most k then
      fun k => if news n k ∧ told n k < most k then told n k + 1 else told n k
    else 0

/-- Decision `n` is given back: for a change every time, for other news only so often. -/
def Falls (n : ℕ) : Prop := change n ∨ ∃ k, news n k ∧ told most change news n k < most k

instance : DecidablePred (Falls most change news) := fun n =>
  inferInstanceAs (Decidable (change n ∨ ∃ k, news n k ∧ told most change news n k < most k))

theorem told_succ {n : ℕ} (h : Falls most change news n) (k : Kind) :
    told most change news (n + 1) k =
      if news n k ∧ told most change news n k < most k then told most change news n k + 1
      else told most change news n k := by
  have h : change n ∨ ∃ k, news n k ∧ told most change news n k < most k := h
  rw [told, ite_eq_left h]

theorem told_le (n : ℕ) : told most change news n ≤ most := by
  induction n with
  | zero => exact fun k => Nat.zero_le _
  | succ n ih =>
    intro k
    by_cases h : Falls most change news n
    · rw [told_succ most change news h]
      split
      · next new => exact new.2
      · exact ih k
    · have h : ¬ (change n ∨ ∃ k, news n k ∧ told most change news n k < most k) := h
      rw [told, ite_eq_right h]
      exact Nat.zero_le _

/-- However much is said and begun during each decision, a fixed share of those that are not given
back for a change is done. -/
theorem le_of_falls (m : ℕ) :
    m ≤ (∑ k, most k + 1) * ((Finset.range m).filter fun n => ¬ Falls most change news n).card +
      ((Finset.range m).filter change).card + ∑ k, most k := by
  have kept : ∀ n, Falls most change news n →
      told most change news n ≤ told most change news (n + 1) := by
    intro n h k
    rw [told_succ most change news h]
    split
    · exact Nat.le_succ _
    · exact le_rfl
  refine le_of_turns (told_le most change news) (fun n h => kept n (not_not.mp h))
    (fun n h c => ?_) m
  have h := not_not.mp h
  obtain ⟨k, new⟩ := h.resolve_left c
  refine Pi.lt_def.mpr ⟨kept n h, k, ?_⟩
  rw [told_succ most change news h, ite_eq_left new]
  exact Nat.lt_succ_self _

end Turns

/-! ## Limits -/

namespace Controls

/-- Two planners count under one topic. In each round both read; the quick one writes first. -/
def round (n : ℕ) : List (Deed Bool Unit) :=
  [⟨true, [((), n)], [()]⟩, ⟨false, [((), n)], [()]⟩]

/-- However often it looks again, a planner that is slower every time never gets on. -/
theorem slow_never_done (n : ℕ) : ∀ d ∈ done (fun _ => n) (round n), d.who = true := by
  simp [round, done, perform, Stands, enter]

/-- And the count grows by one in every round, not by two. -/
theorem round_counts_one (n : ℕ) : run (fun _ => n) (round n) = fun _ => n + 1 := by
  funext t
  simp [round, run, perform, Stands, enter]

/-- Two planners in turn: one says something, while the other's work rests on what it had read
before. `true` is the topic of what is said, `false` that of the work. -/
def polite : ℕ → List (Deed Bool Bool)
  | 0 => []
  | n + 1 => polite n ++ [⟨n % 2 = 0, [], [true]⟩, ⟨n % 2 = 1, [(true, n)], [false]⟩]

theorem run_polite (n : ℕ) : run (fun _ => 0) (polite n) = fun t => if t then n else 0 := by
  induction n with
  | zero => funext t; simp [polite, run]
  | succ n ih =>
    funext t
    rw [polite, run_append, ih]
    cases t <;> simp [run, perform, Stands, enter]

/-- However long they go on, only words are done. -/
theorem talk_stalls (n : ℕ) : ∀ d ∈ done (fun _ => 0) (polite n), false ∉ d.writes := by
  induction n with
  | zero => simp [polite, done]
  | succ n ih =>
    intro d hd
    rw [polite, done_append, run_polite, List.mem_append] at hd
    rcases hd with hd | hd
    · exact ih d hd
    · simp [done, perform, Stands, enter] at hd
      simp [hd]

/-- News of one kind may give back `c` times, and comes during every decision. -/
theorem told_in_talk (c n : ℕ) (k : Unit) :
    told (fun _ => c) (fun _ => False) (fun _ _ => True) n k = n % (c + 1) := by
  induction n with
  | zero => simp [told]
  | succ n ih =>
    have lt : n % (c + 1) < c + 1 := Nat.mod_lt n (by omega)
    have next : (n + 1) % (c + 1) = (n % (c + 1) + 1) % (c + 1) := (Nat.mod_add_mod n (c + 1) 1).symm
    by_cases h : n % (c + 1) < c
    · have falls : Falls (fun _ : Unit => c) (fun _ => False) (fun _ _ => True) n :=
        Or.inr ⟨k, trivial, lt_of_eq_of_lt ih h⟩
      rw [told_succ _ _ _ falls, ih, ite_eq_left ⟨trivial, h⟩, next,
        Nat.mod_eq_of_lt (show n % (c + 1) + 1 < c + 1 by omega)]
    · have full : n % (c + 1) = c := by omega
      have stands : ¬ (False ∨ ∃ k : Unit, True ∧
          told (fun _ => c) (fun _ => False) (fun _ _ => True) n k < c) := by
        rintro (no | ⟨_, -, less⟩)
        · exact no
        · exact h (lt_of_eq_of_lt ih.symm less)
      rw [told, ite_eq_right stands, next, full, Nat.mod_self]
      rfl

/-- Then exactly every `c + 1`-st decision is done: no better share can be promised. -/
theorem turns_in_talk (c n : ℕ) :
    ¬ Falls (fun _ : Unit => c) (fun _ => False) (fun _ _ => True) n ↔ n % (c + 1) = c := by
  have lt : n % (c + 1) < c + 1 := Nat.mod_lt n (by omega)
  simp only [Falls, told_in_talk, true_and, false_or, exists_const]
  omega

/-- Whether the planner was told that somebody spoke, and that somebody uses its file, if a word
makes the next use count as new again. During each decision the other says something and begins to
use the file once more. -/
def renewed : ℕ → Bool × Bool
  | 0 => (false, false)
  | n + 1 =>
    match renewed n with
    | (false, _) => (true, false)
    | (true, false) => (true, false)
    | (true, true) => (false, false)

/-- No decision is ever done: before each there is one kind of news that may give it back. -/
theorem renewed_stalls (n : ℕ) : renewed n ≠ (true, true) := by
  have : ∀ n, renewed (n + 1) = (true, false) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [renewed, ih]
  rcases n with - | n
  · decide
  · rw [this]; decide

omit [DecidableEq Topic] in
/-- A deed that names nothing it rests on is always done. -/
theorem blind_done {r : Room Topic} {d : Deed Who Topic} (h : d.basis = []) : Stands r d := by
  intro p hp
  rw [h] at hp
  exact absurd hp List.not_mem_nil

/-- Two read a count of zero and write without naming it: both are done, though each planned to
make the first entry. Named, one of them is given back. -/
theorem blind_loses :
    (done (fun _ => 0) [(⟨true, [], [()]⟩ : Deed Bool Unit), ⟨false, [], [()]⟩]).length = 2 ∧
    (done (fun _ => 0) (round 0)).length = 1 := by
  constructor <;> simp [round, done, perform, Stands, enter]

end Controls

end Mettapedia.GSLT.Coordination.Deeds
