module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mathlib.Data.Set.Card

/-!
# When does a restart change nothing?

A program is stopped and started again. What it had saved is still there, everything else is gone. Which of the things
it could do before can it still do? And when is there no question at all, now or later, whose answer would give the
restart away?

## Model

States, inputs and questions are those of `TaskRelativeMemory`. A **test** is a list of inputs and then a question, and
`answer` is what comes out. When the program stops in the state `s`, `save s` is left, and `start` makes a state of what
is left. So a restart leads from `s` to `start (save s)`. A stop may come in every state that `occurs`; where the states
count the steps of a piece of work, this is also in the middle of it.

What is asked is a choice. A question about the time of day gives every restart away, and so does one that is answered
before the program is up again. Who doesn't mind a delay asks about what has happened in the end.

## One test: kept, not taken up, not saved

* A start `Keeps` a test if the answer is the same with and without a restart, wherever the restart comes.
* What is saved `Settles` a test if states that leave the same behind answer it alike.
* `Keeps.settles`: a start keeps only what is settled. `one_of_two_goes_wrong`: take two states that leave the same
  behind and answer a test differently. Then every start goes wrong after one of them. So a pair of runs is enough to
  show that a program can't carry a thing over a restart, whatever its start may do.
* A start `TakesUp` what was saved if it leads to a state that occurs, and that would leave the same behind if the
  program were stopped again at once. `TakesUp.keeps_iff`: such a start keeps every test that can be kept. There is
  always one (`exists_takesUp`), and it is the same one for all tests.
* So a thing is lost for one of two reasons. It was not saved, and then no start helps. Or it was saved and the start
  does not take it up (`not_takesUp_of_lost`).

## All tests: nobody can tell

* A restart is `Unnoticed` if all tests are kept.
* `exists_unnoticed_iff`, `exists_unnoticed_iff_supports`: some start achieves that exactly when what is saved supports
  every later answer, in the sense of `TaskRelativeMemory`. The least that can be saved is therefore the Nerode quotient
  there, and `card_profiles_le_saved`: at least as many values have to be told apart on the disk as there are states
  that some later question tells apart.
* `profile_life`: whatever a program does by itself may be left out if it changes no later answer. This holds for a step
  of its own work and for a restart alike, in every order and number. `profile_restarts` is the case of restarts alone.

`Small` is an agent in which all three cases occur. One of its two starts reads the promise it has on record and goes
no further. It leaves the record as it was (`Small.readsOnly_leaves_the_same`), so nothing on the disk shows that the
promise is lost. What is wrong is the state it leads to: a promise on record and nobody at work on it does not occur
otherwise.

## Neighbours

Here a stop loses what the program knows, not what it has done to others. Whether a message had gone out when the program
stopped just then, no record can tell: `Coordination.CrashAmbiguity`. What is kept through many changes of the program
itself, and not only through restarts, is in `Dynamics.RuleChange.Sequences` (exactly what every single change keeps) and
`Dynamics.RuleChange.Drift` (small losses add up to any loss).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.UnnoticedRestart

open Mettapedia.GSLT.Core
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.TaskRelativeMemory

universe u v w z m

variable {State : Type u} {Input : Type v} {Query : Type w} {Result : Query → Type z} {Saved : Type m}

section General

variable (step : State → Input → State) (observe : (q : Query) → State → Result q)
variable (occurs : Set State) (save : State → Saved) (start : Saved → State)

/-! ## One test -/

/-- The answer to a test in a state: first the inputs, then the question. -/
def answer (test : List Input × Query) (s : State) : Result test.2 :=
  observe test.2 (test.1.foldl step s)

/-- A start **keeps** a test: wherever a restart comes, the answer is the one that it would have been without. -/
def Keeps (test : List Input × Query) : Prop :=
  ∀ s ∈ occurs, answer step observe test (start (save s)) = answer step observe test s

/-- What is saved **settles** a test: states that leave the same behind answer it alike. -/
def Settles (test : List Input × Query) : Prop :=
  ∀ s ∈ occurs, ∀ t ∈ occurs, save s = save t → answer step observe test s = answer step observe test t

/-- A start **takes up** what was saved: it leads to a state that occurs and would leave the same behind. -/
def TakesUp : Prop :=
  ∀ s ∈ occurs, start (save s) ∈ occurs ∧ save (start (save s)) = save s

variable {step observe occurs save start}

/-- A start keeps only what is settled by what was saved. -/
theorem Keeps.settles {test : List Input × Query} (keeps : Keeps step observe occurs save start test) :
    Settles step observe occurs save test := by
  intro s hs t ht same
  rw [← keeps s hs, ← keeps t ht, same]

/-- **Not saved, so lost.** Two states leave the same behind and answer a test differently. Then every start goes wrong
after one of the two. -/
theorem one_of_two_goes_wrong {test : List Input × Query} {s t : State} (same : save s = save t)
    (differ : answer step observe test s ≠ answer step observe test t) (start : Saved → State) :
    answer step observe test (start (save s)) ≠ answer step observe test s ∨
      answer step observe test (start (save t)) ≠ answer step observe test t := by
  by_contra! right
  exact differ (right.1.symm.trans ((congrArg (fun v => answer step observe test (start v)) same).trans right.2))

/-- **A start that takes up all that was saved is the best there is**: it keeps every test that any start keeps. -/
theorem TakesUp.keeps_iff (takes : TakesUp occurs save start) {test : List Input × Query} :
    Keeps step observe occurs save start test ↔ Settles step observe occurs save test :=
  ⟨Keeps.settles, fun settled s hs => settled _ (takes s hs).1 s hs (takes s hs).2⟩

/-- **Saved, and lost all the same**: then it is the start that doesn't take up what was saved. -/
theorem not_takesUp_of_lost {test : List Input × Query} (settled : Settles step observe occurs save test)
    (lost : ¬ Keeps step observe occurs save start test) : ¬ TakesUp occurs save start :=
  fun takes => lost (takes.keeps_iff.mpr settled)

variable (occurs save) in
/-- Whatever a program saves, there is a start that takes it up. -/
theorem exists_takesUp [Nonempty State] : ∃ start : Saved → State, TakesUp occurs save start := by
  classical
  refine ⟨fun v => if left : ∃ s ∈ occurs, save s = v then left.choose else Classical.arbitrary State, ?_⟩
  intro s hs
  have left : ∃ t ∈ occurs, save t = save s := ⟨s, hs, rfl⟩
  simpa only [dite_eq_left left] using left.choose_spec

/-! ## All tests -/

variable (step observe occurs save start) in
/-- A restart is **unnoticed**: no inputs and no question afterwards, however many, show that there was one. -/
def Unnoticed : Prop :=
  ∀ s ∈ occurs, profile step observe (start (save s)) = profile step observe s

theorem unnoticed_iff_forall_keeps :
    Unnoticed step observe occurs save start ↔ ∀ test, Keeps step observe occurs save start test := by
  constructor
  · intro same test s hs
    exact congrFun (congrFun (same s hs) test.1) test.2
  · intro keeps s hs
    funext word q
    exact keeps (word, q) s hs

/-- **Some start makes the restart unnoticed exactly when what is saved settles every test.** -/
theorem exists_unnoticed_iff [Nonempty State] :
    (∃ start : Saved → State, Unnoticed step observe occurs save start) ↔
      ∀ test, Settles step observe occurs save test := by
  constructor
  · rintro ⟨start, same⟩ test
    exact (unnoticed_iff_forall_keeps.mp same test).settles
  · intro settled
    obtain ⟨start, takes⟩ := exists_takesUp occurs save
    exact ⟨start, unnoticed_iff_forall_keeps.mpr fun test => takes.keeps_iff.mpr (settled test)⟩

/-- The same in the words of `TaskRelativeMemory`, when every state occurs: what is saved has to be a memory that
supports all later answers. -/
theorem exists_unnoticed_iff_supports [Nonempty State] :
    (∃ start : Saved → State, Unnoticed step observe Set.univ save start) ↔
      (futureFamily step observe).SupportsReadout save := by
  rw [exists_unnoticed_iff, supports_iff_constant]
  constructor
  · intro settled s t same
    funext word q
    exact settled (word, q) s trivial t trivial same
  · intro constant test s _ t _ same
    exact congrFun (congrFun (constant s t same) test.1) test.2

/-- **The least there is to save.** If restarts are unnoticed, then at least as many values are told apart by what is
saved as there are states that some later question tells apart. -/
theorem card_profiles_le_saved (finite : (save '' occurs).Finite)
    (unnoticed : Unnoticed step observe occurs save start) :
    (profile step observe '' occurs).ncard ≤ (save '' occurs).ncard := by
  have image : profile step observe '' occurs = (fun v => profile step observe (start v)) '' (save '' occurs) := by
    rw [Set.image_image]
    exact Set.image_congr fun s hs => (unnoticed s hs).symm
  rw [image]
  exact Set.ncard_image_le finite

/-! ## A whole life -/

/-- States with the same future have it after the same inputs too. -/
theorem profile_foldl {s t : State} (same : profile step observe s = profile step observe t) (word : List Input) :
    profile step observe (word.foldl step s) = profile step observe (word.foldl step t) := by
  induction word generalizing s t with
  | nil => exact same
  | cons input word ih => exact ih (profile_step step observe same input)

/-- **What changes no later answer can be left out.** In a life there are inputs, and there are things that the program
does by itself: a step of its work, a restart. If none of the latter changes an answer, then all later answers are the
ones after the inputs alone, whatever the program did by itself in between, and how often. -/
theorem profile_life {Own : Type*} (act : Own → State → State)
    (after_input : ∀ s ∈ occurs, ∀ input, step s input ∈ occurs)
    (after_own : ∀ s ∈ occurs, ∀ own, act own s ∈ occurs)
    (silent : ∀ s ∈ occurs, ∀ own, profile step observe (act own s) = profile step observe s)
    (life : List (Input ⊕ Own)) {s : State} (hs : s ∈ occurs) :
    profile step observe (life.foldl (fun now => Sum.elim (step now) fun own => act own now) s) =
      profile step observe ((life.filterMap Sum.getLeft?).foldl step s) := by
  induction life generalizing s with
  | nil => rfl
  | cons event life ih =>
    cases event with
    | inl input => exact ih (after_input s hs input)
    | inr own => exact (ih (after_own s hs own)).trans (profile_foldl (silent s hs own) _)

/-- **Any number of restarts, at any moments.** -/
theorem profile_restarts (unnoticed : Unnoticed step observe occurs save start)
    (after_input : ∀ s ∈ occurs, ∀ input, step s input ∈ occurs)
    (after_restart : ∀ s ∈ occurs, start (save s) ∈ occurs)
    (life : List (Input ⊕ Unit)) {s : State} (hs : s ∈ occurs) :
    profile step observe (life.foldl (fun now => Sum.elim (step now) fun _ => start (save now)) s) =
      profile step observe ((life.filterMap Sum.getLeft?).foldl step s) :=
  profile_life (fun _ now => start (save now)) after_input (fun s hs _ => after_restart s hs)
    (fun s hs _ => unnoticed s hs) life hs

end General

/-! ## A small agent in which all three cases occur -/

/-- An agent has a note, a promise on record, somebody at work on the promise, and a rule that is only in its head. -/
structure Small where
  note : Bool
  promised : Bool
  atWork : Bool
  rule : Bool
  deriving DecidableEq

namespace Small

/-- What it can be told. -/
inductive Tell
  | note
  | promise
  | rule

/-- What it can be asked. -/
inductive Ask
  | note
  | atWork
  | rule

def step (s : Small) : Tell → Small
  | .note => { s with note := true }
  | .promise => { s with promised := true, atWork := true }
  | .rule => { s with rule := true }

def observe : Ask → Small → Bool
  | .note, s => s.note
  | .atWork, s => s.atWork
  | .rule, s => s.rule

/-- As long as it runs, somebody is at work on what it has promised. -/
def occurs : Set Small := { s | s.atWork = s.promised }

/-- The note and the promise are on the disk. -/
def save (s : Small) : Bool × Bool := (s.note, s.promised)

/-- A start that reads both and leaves the promise at that. -/
def readsOnly (v : Bool × Bool) : Small := ⟨v.1, v.2, false, false⟩

/-- A start that goes on with what was promised. -/
def goesOn (v : Bool × Bool) : Small := ⟨v.1, v.2, v.2, false⟩

/-- The note is kept by both. -/
theorem note_kept : Keeps step observe occurs save readsOnly ([], .note) ∧
    Keeps step observe occurs save goesOn ([], .note) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The start that goes on takes up all that was saved, the other one doesn't. -/
theorem goesOn_takesUp : TakesUp occurs save goesOn := fun _ _ => ⟨rfl, rfl⟩

/-- The disk after the start that only reads is the one before it. -/
theorem readsOnly_leaves_the_same (s : Small) : save (readsOnly (save s)) = save s := rfl

/-- And yet it doesn't take up what was saved. -/
theorem readsOnly_not_takesUp : ¬ TakesUp occurs save readsOnly := fun takes =>
  Bool.false_ne_true (takes ⟨false, true, true, false⟩ rfl).1

/-- Saved, and lost by the start that only reads. -/
theorem promise_lost : Settles step observe occurs save ([], .atWork) ∧
    ¬ Keeps step observe occurs save readsOnly ([], .atWork) := by
  refine ⟨(goesOn_takesUp.keeps_iff).mp fun s hs => ?_, fun keeps => ?_⟩
  · exact (show s.atWork = s.promised from hs).symm
  · exact Bool.false_ne_true (keeps ⟨false, true, true, false⟩ rfl)

/-- Saved, and kept by the start that goes on. -/
theorem promise_kept : Keeps step observe occurs save goesOn ([], .atWork) :=
  goesOn_takesUp.keeps_iff.mpr promise_lost.1

/-- Not saved: no start keeps the rule. -/
theorem rule_lost (start : Bool × Bool → Small) : ¬ Keeps step observe occurs save start ([], .rule) := by
  intro keeps
  have same := keeps.settles ⟨false, false, false, false⟩ rfl ⟨false, false, false, true⟩ rfl rfl
  exact Bool.false_ne_true same

end Small

end Mettapedia.GSLT.UnnoticedRestart
