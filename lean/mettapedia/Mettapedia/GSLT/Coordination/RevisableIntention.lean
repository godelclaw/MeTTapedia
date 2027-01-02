module

public import Mettapedia.GSLT.Coordination.UnnoticedRestart
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# When a pending intention survives a handoff

A one-shot instruction needs two independently arriving cues with the same
key. The two sides can arrive in either order. The question available to an
observer is only whether a proposed next event would produce a report, and
where. The observer never gets to read the pending state.

For this question family two events already distinguish every relevant state,
and one need not suffice. The output history to date can even be identical.
This is about the causal link from an earlier instruction to later action,
not a criterion for personal identity. The delivered event is already
identified by its producer and registration. External delivery, acquisition,
and the allocation of fresh registration identifiers are separate problems.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Coordination.RevisableIntention

open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.GSLT.UnnoticedRestart

structure Plan (K : Type) where
  revision : Nat
  target : String
  pending : K → Option Bool

abbrev State (K : Type) := Option (Plan K)

inductive Input (K : Type) where
  | start (revision : Nat) (target : String)
  | withdraw (revision : Nat)
  | cue (revision : Nat) (key : K) (side : Bool)
  | unrelated

variable {K : Type}

def fresh (r : Nat) (whereTo : String) : State K :=
  some ⟨r, whereTo, fun _ => none⟩

def report (e : Input K) (s : State K) : Option String :=
  match e, s with
  | .cue r k b, some p =>
    if r = p.revision ∧ p.pending k = some (!b) then some p.target else none
  | _, _ => none

variable [DecidableEq K]

def step (s : State K) : Input K → State K
  | .start r whereTo => fresh r whereTo
  | .withdraw r => if s.map Plan.revision = some r then none else s
  | .unrelated => s
  | .cue r k b =>
    match s with
    | none => none
    | some p =>
      if r ≠ p.revision then some p
      else if p.pending k = some (!b) then none
      else some {p with pending := Function.update p.pending k (some b)}

theorem completion (r : Nat) (t : String) (k : K) (b : Bool) :
    let s := step (fresh r t) (.cue r k b)
    report (.cue r k (!b)) s = some t ∧ step s (.cue r k (!b)) = none := by
  simp [step, fresh, report]

theorem stale (p : Plan K) {r : Nat} (old : r ≠ p.revision) (k : K) (b : Bool) :
    step (some p) (.cue r k b) = some p ∧ report (.cue r k b) (some p) = none ∧
    step (some p) (.withdraw r) = some p := by
  simp [step, report, old, Ne.symm old]

theorem revision_clears_the_half_match (s : State K) (r : Nat) (t : String) (k : K) (b : Bool) :
    report (.cue r k b) (step s (.start r t)) = none := by
  simp [report, step, fresh]

theorem no_action_after_withdrawal (p : Plan K) (e : Input K) :
    report e (step (some p) (.withdraw p.revision)) = none := by
  cases e <;> simp [step, report]

/-- Observable solely by sending at most two cues. Either the first one
matches, or the second one completes the pair if this revision is active. -/
def probe (s : State K) (r : Nat) (k : K) :=
  (report (.cue r k true) s).or
    (report (.cue r k false) (step s (.cue r k true)))

theorem probe_value (p : Plan K) (r : Nat) (k : K) :
    probe (some p) r k = if r = p.revision then some p.target else none := by
  by_cases eq : r = p.revision
  · by_cases filled : p.pending k = some false <;>
      simp [probe, step, report, eq, filled, Option.or]
  · simp [probe, step, report, eq, Option.or]

def Agrees (s t : State K) : Prop :=
  (∀ e, report e s = report e t) ∧
  (∀ a b, report b (step s a) = report b (step t a))

theorem same_probe {s t : State K} (h : Agrees s t) (r : Nat) (k : K) :
    probe s r k = probe t r k := by
  unfold probe
  rw [h.1, h.2]

theorem one_cue_insufficient (r : Nat) (t : String) (k : K) :
    (∀ e : Input K, report e (fresh r t) = report e none) ∧
    probe (fresh r t) r k ≠ probe none r k := by
  constructor
  · intro e; cases e <;> simp [report, fresh]
  · simp [fresh, probe_value, show probe (none : State K) r k = none from rfl]

theorem two_cues_suffice [Nonempty K] (s t : State K) : Agrees s t ↔ s = t := by
  refine ⟨fun h => ?_, fun eq => by subst t; exact ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  obtain ⟨k⟩ := ‹Nonempty K›
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some q =>
      have bad := same_probe h q.revision k
      rw [probe_value, ite_eq_left rfl] at bad
      contradiction
  | some p =>
    cases t with
    | none =>
      have bad := same_probe h p.revision k
      rw [probe_value, ite_eq_left rfl] at bad
      contradiction
    | some q =>
      have eq := same_probe h p.revision k
      rw [probe_value, probe_value, ite_eq_left rfl] at eq
      split at eq
      · rename_i rev
        have target := Option.some.inj eq
        have seen : p.pending = q.pending := by
          funext x
          have a := h.1 (.cue p.revision x true)
          have b := h.1 (.cue p.revision x false)
          cases hp : p.pending x <;> cases hq : q.pending x <;>
            simp [report, rev, hp, hq] at a b ⊢ <;> grind
        cases p; cases q; simp_all
      · contradiction

/-- All future tests, using the existing task-relative memory construction. -/
abbrev answers (s : State K) :=
  profile (Result := fun _ => Option String) step report s

theorem answers_iff [Nonempty K] (s t : State K) : answers s = answers t ↔ s = t := by
  refine ⟨fun h => (two_cues_suffice s t).mp ?_, by rintro rfl; rfl⟩
  exact ⟨fun e => congrFun (congrFun h []) e, fun a b => congrFun (congrFun h [a]) b⟩

theorem restore_iff [Nonempty K] {M : Type} (save : State K → M) (load : M → State K) :
    Unnoticed (Result := fun _ => Option String) step report Set.univ save load ↔
      Function.LeftInverse load save := by
  constructor
  · intro h s
    exact (answers_iff _ _).mp (h s (Set.mem_univ _))
  · intro h s _
    exact congrArg answers (h s)

/-- Arbitrary lossless transfers can be interleaved with the program.
Apply the general restart theorem, then use separation by two cues. -/
theorem arbitrary_cuts [Nonempty K] {M : Type} (save : State K → M) (load : M → State K)
    (ok : Function.LeftInverse load save) (s : State K) (trace : List (Input K ⊕ Unit)) :
    trace.foldl (fun x => Sum.elim (step x) fun _ => load (save x)) s =
    (trace.filterMap Sum.getLeft?).foldl step s := by
  exact (answers_iff _ _).mp (profile_restarts ((restore_iff save load).mpr ok)
    (fun _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) trace (Set.mem_univ s))

/-- For this program every sufficient memory must distinguish different
pending plans, even when no report has been emitted. -/
theorem sufficient_iff [Nonempty K] {M : Type} (memory : State K → M) :
    (futureFamily (Result := fun _ => Option String) step report).SupportsReadout memory ↔
      Function.Injective memory := by
  rw [supports_iff_constant]
  exact ⟨fun h a b eq => (answers_iff a b).mp (h a b eq),
    fun h a b eq => congrArg answers (h eq)⟩

/-- Each partially filled pattern can actually arise before a match.
Each key on the list receives at most one side. -/
theorem reachable_partial (r : Nat) (t : String) (pending : K → Option Bool)
    (keys : List K) (hn : keys.Nodup) :
    ∃ word : List (Input K), word.foldl step (fresh r t) =
       some ⟨r, t, fun k => if k ∈ keys then pending k else none⟩ := by
  induction keys with
  | nil => exact ⟨[], by simp [fresh]⟩
  | cons k ks ih =>
    obtain ⟨outside, distinct⟩ := List.nodup_cons.mp hn
    obtain ⟨word, hw⟩ := ih distinct
    cases hv : pending k with
    | none =>
      refine ⟨word, ?_⟩
      rw [hw]
      congr 2
      funext a
      by_cases h : a = k
      · subst a; simp [hv, outside]
      · simp [h]
    | some b =>
      refine ⟨word ++ [.cue r k b], ?_⟩
      rw [List.foldl_append, hw]
      simp only [List.foldl_cons, List.foldl_nil, step]
      simp [outside]
      funext a
      by_cases h : a = k
      · subst a; simp [hv]
      · simp [h, Function.update_of_ne]

theorem reachable [Fintype K] (r : Nat) (t : String) (pending : K → Option Bool) :
    ∃ word : List (Input K), word.foldl step (fresh r t) = some ⟨r, t, pending⟩ := by
  simpa using reachable_partial r t pending Finset.univ.toList (Finset.nodup_toList _)

/-- With a fixed live binding there are exactly three possibilities per
key. The lower bound needs only tests on those reachable states, with
no access to records or representation details. -/
theorem three_per_key [Fintype K] [Nonempty K] {M : Type} [Fintype M]
    (save : (K → Option Bool) → M) (r : Nat) (t : String)
    (adequate : ∀ a b, save a = save b →
       Agrees (some ⟨r, t, a⟩) (some ⟨r, t, b⟩)) :
    3 ^ Fintype.card K ≤ Fintype.card M := by
  have inj : Function.Injective save := by
    intro a b eq
    have same := (two_cues_suffice _ _).mp (adequate a b eq)
    exact congrArg Plan.pending (Option.some.inj same)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective save inj

/-- A controller can reproduce every ordinary success while ignoring
withdrawals. The distinguishing test must intervene. -/
def ignoresWithdrawal (s : State K) (e : Input K) : State K :=
  match e with
  | .withdraw _ => s
  | other => step s other

theorem ordinary_trials_cannot_tell (s : State K) (word : List (Input K))
    (ordinary : ∀ r, Input.withdraw r ∉ word) :
    word.foldl ignoresWithdrawal s = word.foldl step s := by
  induction word generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have ok : ∀ r, Input.withdraw r ∉ rest := fun r mem => ordinary r (by simp [mem])
    rw [List.foldl_cons, List.foldl_cons, ih _ ok]
    cases e with
    | withdraw r => exact (ordinary r (by simp)).elim
    | _ => rfl

theorem withdrawal_exposes_difference (r : Nat) (t : String) (k : K) :
    let s := step (fresh r t) (.cue r k true)
    report (.cue r k false) (step s (.withdraw r)) = none ∧
    report (.cue r k false) (ignoresWithdrawal s (.withdraw r)) = some t := by
  simp [step, fresh, report, ignoresWithdrawal]

/-- After replacement, a late half of the old pair cannot complete the
new pair exactly when the two registrations are distinguished. -/
theorem late_half_iff (s : State K) (old current : Nat) (t : String) (k : K) :
    let newPlan := step s (.start current t)
    let half := step newPlan (.cue current k true)
    report (.cue old k false) half = none ↔ old ≠ current := by
  simp [step, fresh, report]

end Mettapedia.GSLT.Coordination.RevisableIntention
