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

* `goes_succ`, `each_of_falls`: let some news give a decision back only if the one before it was
  done. Then a planner that was given back has its turn, and two decisions in a row fall only by
  news that gives back every time.
* `le_of_turns`: of any `m` decisions of one planner that do not fall by such news about half are
  done at least, whatever the others do and however quick they are.

What a deed may ignore in its turn is for the deed to say: words, but also a change that it would
notice itself, as one that replaces lines notices when they are gone.

## What the rule without turns does not guarantee

* `Controls.slow_never_done`: a planner that is always slower than another falls every time. The
  rule itself gives nobody a turn.
* `Controls.talk_stalls`: if all work rests on having read what others say, two planners that
  only tell each other to go first never get to work, though each deed that falls does so because
  another was done.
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

/-! ## A turn after each fall -/

section Turns

variable (once each : ℕ → Prop) [DecidablePred once] [DecidablePred each]

/-- Whether a planner's decision `n` is done. News of the kind `each n` always gives it back, news
of the kind `once n` only if the decision before it was done. -/
def goes : ℕ → Bool
  | 0 => !decide (each 0) && !decide (once 0)
  | n + 1 => !decide (each (n + 1)) && (!goes n || !decide (once (n + 1)))

/-- After a fall a planner has its turn: only news that gives back every time can stop it. -/
theorem goes_succ {n : ℕ} (fell : goes once each n = false) (h : ¬ each (n + 1)) :
    goes once each (n + 1) = true := by
  simp [goes, fell, h]

/-- Two falls in a row: the second is due to news that gives back every time. -/
theorem each_of_falls {n : ℕ} (fell : goes once each n = false)
    (again : goes once each (n + 1) = false) : each (n + 1) := by
  by_contra h
  rw [goes_succ once each fell h] at again
  exact absurd again (by decide)

/-- Of the first `m` decisions about half are done or fall by news that gives back every time. -/
theorem le_of_turns (m : ℕ) :
    m ≤ 2 * ((Finset.range m).filter fun n => goes once each n = true).card +
      2 * ((Finset.range m).filter each).card + 1 := by
  -- Without the one more, unless the last decision fell by news of the other kind.
  have strong : ∀ m, m ≤ 2 * ((Finset.range m).filter fun n => goes once each n = true).card +
        2 * ((Finset.range m).filter each).card ∨
      (∃ n, m = n + 1 ∧ goes once each n = false ∧ ¬ each n) ∧
        m ≤ 2 * ((Finset.range m).filter fun n => goes once each n = true).card +
          2 * ((Finset.range m).filter each).card + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have fresh : ∀ p : ℕ → Prop, ∀ [DecidablePred p], m ∉ (Finset.range m).filter p := by simp
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      by_cases g : goes once each m = true
      · left
        rw [ite_eq_left g, Finset.card_insert_of_notMem (fresh _)]
        by_cases e : each m
        · rw [ite_eq_left e, Finset.card_insert_of_notMem (fresh _)]
          rcases ih with ih | ⟨-, ih⟩ <;> omega
        · rw [ite_eq_right e]
          rcases ih with ih | ⟨-, ih⟩ <;> omega
      · rw [ite_eq_right g]
        rw [Bool.not_eq_true] at g
        by_cases e : each m
        · left
          rw [ite_eq_left e, Finset.card_insert_of_notMem (fresh _)]
          rcases ih with ih | ⟨-, ih⟩ <;> omega
        · right
          rw [ite_eq_right e]
          refine ⟨⟨m, rfl, g, e⟩, ?_⟩
          rcases ih with ih | ⟨⟨n, rfl, fell, -⟩, -⟩
          · omega
          · exact absurd (each_of_falls once each fell g) e
  rcases strong m with h | ⟨-, h⟩ <;> omega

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

/-- With turns every second decision is done, though somebody speaks during each. -/
theorem turns_in_talk (n : ℕ) : goes (fun _ => True) (fun _ => False) n = decide (n % 2 = 1) := by
  induction n with
  | zero => simp [goes]
  | succ n ih => rw [goes, ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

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
