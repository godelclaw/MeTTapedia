module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.Finset.SDiff

/-!
# Learning when to try again

A proposal includes the goal and the action under consideration. A check
can succeed, establish a blocker, or be inconclusive. An old diagnosis
only excludes a proposal if the same obstacle can still be established
for that proposal in the current state. The fresh check could report a
different reason. Uncertainty remains visible to the caller.

Each comparison is for one snapshot and a fixed candidate order. There
is no assumption about the similarity of two task descriptions. Only
pure checks can be skipped. A change to external state needs its own
authorization and commit. Work counts logical checks. A concrete runner
can save each result once for both the decision and the next visit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.RecurringDecision

variable {State Proposal Reason : Type*}

inductive Result (Reason : Type*) where
  | pass
  | blocked (why : Reason)
  | unknown
  deriving DecidableEq, Repr

def Result.reason : Result Reason → Option Reason
  | .blocked r => some r
  | _ => none

/-- A blocker may cover several proposals. The first law is required
for safe reuse. The second ensures a failure teaches a usable reason. -/
structure Check (State Proposal Reason : Type*) where
  test : State → Proposal → Result Reason
  applies : State → Proposal → Reason → Bool
  sound : ∀ s a r, applies s a r = true → ∃ q, test s a = .blocked q
  learn : ∀ s a r, test s a = .blocked r → applies s a r = true

variable (f : Check State Proposal Reason) (s : State) (known : Finset Reason)

/-- The only reason to skip a proposal is a currently applicable blocker. -/
def skip (a : Proposal) : Bool :=
  decide (∃ r ∈ known, f.applies s a r = true)

def keep (a : Proposal) : Bool := !(skip f s known a)

def blocked (a : Proposal) : Bool := (f.test s a).reason.isSome

theorem skip_sound {a : Proposal} (h : skip f s known a = true) :
    blocked f s a = true := by
  obtain ⟨r, _, now⟩ := of_decide_eq_true h
  obtain ⟨q, bad⟩ := f.sound s a r now
  simp [blocked, bad, Result.reason]

theorem keep_if_not_blocked {a : Proposal} (h : ¬ blocked f s a = true) :
    keep f s known a = true := by
  cases e : skip f s known a
  · simp [keep, e]
  · exact False.elim (h (skip_sound f s known e))

theorem keep_of_unknown {a : Proposal} (h : f.test s a = .unknown) :
    keep f s known a = true := by
  exact keep_if_not_blocked f s known (by simp [blocked, h, Result.reason])

/-- If all previously recorded reasons have expired, the proposal
is available again. Expiry alone cannot certify success. -/
theorem reopen_iff (a : Proposal) :
    keep f s known a = true ↔ ∀ r ∈ known, f.applies s a r = false := by
  simp [keep, skip]

/-- Search stops at the first successful or inconclusive check. -/
def boundary (xs : List Proposal) : Option Proposal :=
  xs.find? (fun a => !(blocked f s a))

def failures (xs : List Proposal) := xs.takeWhile (blocked f s)

theorem boundary_filter (xs : List Proposal) :
    boundary f s (xs.filter (keep f s known)) = boundary f s xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : blocked f s a = true
    · cases e : keep f s known a <;> simp [e, boundary, h] at ih ⊢ <;> exact ih
    · have kept := keep_if_not_blocked f s known h
      simp [kept, boundary, h]

theorem failures_filter (xs : List Proposal) :
    failures f s (xs.filter (keep f s known)) =
      (failures f s xs).filter (keep f s known) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : blocked f s a = true
    · cases e : keep f s known a <;> simp [e, failures, h] at ih ⊢ <;> exact ih
    · have kept := keep_if_not_blocked f s known h
      simp [kept, failures, h]

/-- Work counts full checks. Time spent consulting memory is accounted for
separately. There is one final check exactly when the boundary exists. -/
def work (xs : List Proposal) : Nat :=
  (failures f s xs).length + (boundary f s xs).toList.length

def avoided (xs : List Proposal) : Nat :=
  ((failures f s xs).filter (skip f s known)).length

theorem work_saved (xs : List Proposal) :
    work f s (xs.filter (keep f s known)) + avoided f s known xs = work f s xs := by
  unfold work avoided
  rw [failures_filter, boundary_filter]
  have h := List.length_eq_length_filter_add (l := failures f s xs) (skip f s known)
  unfold keep
  omega

/-- A positive answer here is a reached boundary. The caller must still
distinguish a pass from an inconclusive outcome. -/
def within (budget : Nat) (xs : List Proposal) : Option Proposal :=
  boundary f s (xs.take budget)

theorem within_eq (budget : Nat) (xs : List Proposal) :
    within f s budget xs =
      if work f s xs ≤ budget then boundary f s xs else none := by
  induction xs generalizing budget with
  | nil => simp [within, boundary]
  | cons a xs ih =>
    cases budget with
    | zero =>
      cases h : blocked f s a <;> simp [within, work, failures, boundary, h]
    | succ budget =>
      cases h : blocked f s a with
      | false => simp [within, work, failures, boundary, h]
      | true =>
        have w : work f s (a :: xs) = work f s xs + 1 := by
          simp [work, failures, boundary, h, Nat.add_right_comm]
        simpa [within, boundary, h, w] using ih budget

theorem within_iff (xs : List Proposal) (budget : Nat) (a : Proposal) :
    within f s budget (xs.filter (keep f s known)) = some a ↔
      boundary f s xs = some a ∧ work f s xs ≤ budget + avoided f s known xs := by
  have workEq := work_saved f s known xs
  rw [within_eq, boundary_filter]
  split <;> simp_all <;> omega

theorem preserves (xs : List Proposal) (budget : Nat) {a : Proposal}
    (found : within f s budget xs = some a) :
    within f s budget (xs.filter (keep f s known)) = some a := by
  rw [within_eq] at found
  split at found
  · exact (within_iff ..).mpr ⟨found, by omega⟩
  · contradiction

/-- Strict savings require the price of using the evidence to fit
inside the work it replaces. Cost units are chosen by the caller. -/
theorem worthwhile_iff (xs : List Proposal) (checkCost overhead : Nat) :
    checkCost * work f s (xs.filter (keep f s known)) + overhead < checkCost * work f s xs ↔
      overhead < checkCost * avoided f s known xs := by
  rw [← work_saved f s known xs, Nat.mul_add, Nat.add_lt_add_iff_left]

/-! ## Sharing a diagnosis

Proposals in a wave see the same memory before any new result is
published. The next wave sees the union of established blockers less
any entries retired at the boundary. This counts completed checks that
returned a blocker. An inconclusive check earns no exclusion.
-/

def discover (a : Proposal) : Option Reason :=
  if skip f s known a then none else (f.test s a).reason

def reports (xs : List Proposal) : List Reason :=
  xs.filterMap (discover f s known)

theorem fresh {xs : List Proposal} {r : Reason} (h : r ∈ reports f s known xs) :
    r ∉ known := by
  obtain ⟨a, _, returned⟩ := List.mem_filterMap.mp h
  unfold discover at returned
  split at returned
  · contradiction
  next available =>
    have hit : f.test s a = .blocked r := by
      cases eq : f.test s a <;> simp [eq, Result.reason] at returned
      rw [returned]
    intro old
    exact available (decide_eq_true ⟨r, old, f.learn s a r hit⟩)

variable [DecidableEq Reason]

theorem disjoint_reports (xs : List Proposal) :
    Disjoint known (reports f s known xs).toFinset := by
  rw [Finset.disjoint_left]
  exact fun _ old here => fresh f s known (List.mem_toFinset.mp here) old

theorem merge (xs ys : List Proposal) :
    (reports f s known (xs ++ ys)).toFinset =
      (reports f s known xs).toFinset ∪ (reports f s known ys).toFinset := by
  simp [reports]

/-- Every checked failure immediately applies to the same proposal
at the same snapshot if we retain the reason. -/
theorem learns {xs : List Proposal} {a : Proposal} {r : Reason} (offered : a ∈ xs)
    (failed : f.test s a = .blocked r) :
    skip f s (known ∪ (reports f s known xs).toFinset) a = true := by
  by_cases old : skip f s known a = true
  · obtain ⟨k, hk, valid⟩ := of_decide_eq_true old
    exact decide_eq_true ⟨k, Finset.mem_union_left _ hk, valid⟩
  have found : r ∈ reports f s known xs :=
    List.mem_filterMap.mpr ⟨a, offered, by simp [discover, old, failed, Result.reason]⟩
  exact decide_eq_true ⟨r, Finset.mem_union_right _ (List.mem_toFinset.mpr found), f.learn s a r failed⟩

structure Wave (State Proposal Reason : Type*) where
  context : State
  proposals : List Proposal
  retire : Finset Reason := ∅

structure Account (Reason : Type*) where
  memory : Finset Reason
  failed : Nat
  forgotten : Nat

def run : Finset Reason → List (Wave State Proposal Reason) → Account Reason
  | bank, [] => ⟨bank, 0, 0⟩
  | bank, w :: ws =>
    let seen := reports f w.context bank w.proposals
    let combined := bank ∪ seen.toFinset
    let later := run (combined \ w.retire) ws
    ⟨later.memory, seen.length + later.failed, (combined ∩ w.retire).card + later.forgotten⟩

private theorem duplicates (xs : List Reason) {width : Nat} (fits : xs.length ≤ width) :
    xs.length ≤ width * xs.toFinset.card := by
  cases xs with
  | nil => simp
  | cons r rs =>
    have member : r ∈ (r :: rs).toFinset := by simp
    have pos := Finset.card_pos.mpr ⟨r, member⟩
    exact fits.trans (Nat.le_mul_of_pos_right _ pos)

/-- At most one wave of duplicate failures per new reason, plus the
price of forgetting. With one checker and no eviction, each distinct
blocker is paid for at most once across the entire history. -/
theorem failure_bound (width : Nat) (ws : List (Wave State Proposal Reason))
    (fits : ∀ w ∈ ws, w.proposals.length ≤ width) :
    let endState := run f known ws
    endState.failed + width * known.card ≤
      width * (endState.memory.card + endState.forgotten) := by
  induction ws generalizing known with
  | nil => simp [run]
  | cons w ws ih =>
    let seen := reports f w.context known w.proposals
    let combined := known ∪ seen.toFinset
    have sized : seen.length ≤ width :=
      (List.length_filterMap_le _ _).trans (fits w (by simp))
    have step := duplicates seen sized
    have count : (combined \ w.retire).card + (combined ∩ w.retire).card =
        known.card + seen.toFinset.card :=
      (Finset.card_sdiff_add_card_inter _ _).trans
        (Finset.card_union_of_disjoint (disjoint_reports f w.context known w.proposals))
    have slots := congrArg (width * ·) count
    have tail := ih (combined \ w.retire) (fun u hu => fits u (List.mem_cons_of_mem _ hu))
    let final := run f (combined \ w.retire) ws
    change seen.length + final.failed + width * known.card ≤
      width * (final.memory.card + ((combined ∩ w.retire).card + final.forgotten))
    change final.failed + width * (combined \ w.retire).card ≤
      width * (final.memory.card + final.forgotten) at tail
    simp only [Nat.mul_add] at slots tail ⊢
    omega

/-! ## Successive visits to one job

A visit has an allowance of full checks. Only the blocked prefix
actually examined contributes new reasons. No entries are retired
between these visits. Earlier results may be shared across proposals.
-/

def remaining (xs : List Proposal) :=
  failures f s (xs.filter (keep f s known))

def learnFrom (budget : Nat) (xs : List Proposal) :=
  let tried := failures f s ((xs.filter (keep f s known)).take budget)
  known ∪ (reports f s known tried).toFinset

omit [DecidableEq Reason] in
/-- The order of taking the allowance and stopping at the first
unresolved or successful position does not change the learned prefix. -/
theorem take_failures (budget : Nat) (xs : List Proposal) :
    (failures f s xs).take budget = failures f s (xs.take budget) := by
  induction xs generalizing budget with
  | nil => simp [failures]
  | cons a xs ih =>
    cases budget with
    | zero => simp [failures]
    | succ k =>
      cases h : blocked f s a <;> simp [h, failures] at ih ⊢
      exact ih k

omit [DecidableEq Reason] in
theorem filter_more {more : Finset Reason} (extendsBank : known ⊆ more)
    (xs : List Proposal) :
    remaining f s more xs = (remaining f s known xs).filter (keep f s more) := by
  have one (a : Proposal) :
      (keep f s more a && keep f s known a) = keep f s more a := by
    cases e : keep f s more a
    · simp
    · have h := (reopen_iff f s more a).mp e
      simp [(reopen_iff f s known a).mpr (fun r hr => h r (extendsBank hr))]
  simp only [remaining, failures_filter, List.filter_filter, one]

theorem advances (budget : Nat) (xs : List Proposal) :
    (remaining f s (learnFrom f s known budget xs) xs).length ≤
      (remaining f s known xs).length - budget := by
  let tried := remaining f s known xs
  let next := learnFrom f s known budget xs
  have sub : known ⊆ next := Finset.subset_union_left
  have drop : (tried.take budget).filter (keep f s next) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have rejected : blocked f s a = true :=
      List.mem_takeWhile_imp (List.mem_of_mem_take ha)
    have h : ∃ r, f.test s a = .blocked r := by
      cases eq : f.test s a <;> simp [blocked, eq, Result.reason] at rejected ⊢
    obtain ⟨_, bad⟩ := h
    have holds : skip f s next a = true := by
      unfold next learnFrom
      rw [← take_failures]
      exact learns f s known ha bad
    simp [keep, holds]
  rw [filter_more f s known sub]
  change (tried.filter (keep f s next)).length ≤ tried.length - budget
  have split : tried.filter (keep f s next) =
      (tried.drop budget).filter (keep f s next) := by
    have h := congrArg (List.filter (keep f s next)) (List.take_append_drop budget tried)
    rw [List.filter_append, drop, List.nil_append] at h
    exact h.symm
  rw [split, ← List.length_drop]
  exact List.length_filter_le ..

def visits (budget : Nat) (xs : List Proposal) : Nat → Finset Reason
  | 0 => known
  | n+1 => learnFrom f s (visits budget xs n) budget xs

/-- A fixed allowance spread across visits clears at least the same
failed prefix as spending it at once. Sharing a reason can do better. -/
theorem after_visits (budget : Nat) (xs : List Proposal) (n : Nat) :
    (remaining f s (visits f s known budget xs n) xs).length ≤
      (remaining f s known xs).length - n * budget := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits, Nat.succ_mul, ← Nat.sub_sub]
    exact (advances f s _ budget xs).trans (Nat.sub_le_sub_right ih budget)

/-- Once enough checks have been spent on the blocked prefix, a single
further check suffices for the first candidate that is still open. -/
theorem one_more (budget : Nat) (xs : List Proposal) (n : Nat)
    (enough : (remaining f s known xs).length ≤ n * budget) :
    within f s 1 (xs.filter (keep f s (visits f s known budget xs n))) = boundary f s xs := by
  have len := after_visits f s known budget xs n
  rw [Nat.sub_eq_zero_of_le enough] at len
  rw [within_eq, ite_eq_left, boundary_filter]
  unfold work
  unfold remaining at len
  cases boundary f s (xs.filter (keep f s (visits f s known budget xs n))) <;> simp_all

/-! ## A check built from prerequisites

A key names a requirement under the rule and goal that give it its
meaning. The current recipe may change. A missing observation is
different from an observation that the prerequisite is false.
-/

section Requirements

variable (needs : State → Proposal → List Reason)
    (read : State → Reason → Option Bool)

def inspect (state : State) (a : Proposal) : Result Reason :=
  let keys := needs state a
  match keys.find? (fun r => read state r == some false) with
  | some r => .blocked r
  | none => if keys.any (fun r => (read state r).isNone) then .unknown else .pass

/-- Only one negative observation must still apply. The test can now
find another blocker first, even one that was previously absent. -/
def prerequisites : Check State Proposal Reason where
  test := inspect needs read
  applies st a r := decide (r ∈ needs st a) && (read st r == some false)
  sound := by
    intro st a r skip
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at skip
    simp only [inspect]
    split
    · exact ⟨_, rfl⟩
    next none =>
      have := List.find?_eq_none.mp none r skip.1
      simp [skip.2] at this
  learn := by
    intro st a r hit
    simp only [inspect] at hit
    split at hit
    next found =>
      cases hit
      have failed := List.find?_some found
      exact (Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (List.mem_of_find?_eq_some found), failed⟩
    · split at hit <;> contradiction

theorem applies_iff (a : Proposal) :
    skip (prerequisites needs read) s known a = true ↔
      ∃ r ∈ known, r ∈ needs s a ∧ read s r = some false := by
  simp [skip, prerequisites]

end Requirements

namespace Example

/-- Two routes for a build and one independent check. Only the two
build routes require the compiler. One also requires the cache. -/
inductive Attempt | cached | rebuild | inspectSource deriving DecidableEq
inductive Need | cache | compiler deriving DecidableEq

open Attempt Need

abbrev Snapshot := Need → Option Bool

def needs : Snapshot → Attempt → List Need
  | _, .cached => [.compiler, .cache]
  | _, .rebuild => [.compiler]
  | _, .inspectSource => []

def check : Check Snapshot Attempt Need := prerequisites needs (fun s => s)

def cold : Snapshot
  | .cache => some false
  | .compiler => some true

def warm : Snapshot := fun _ => some true
def unavailable : Snapshot := fun _ => none
def slate := [cached, rebuild]
def learned := learnFrom check cold ∅ 1 slate

theorem second_visit :
    within check cold 1 slate = none ∧
    learned = {cache} ∧
    within check cold 1 (slate.filter (keep check cold learned)) = some rebuild := by decide

/-- A fixed blacklist would suppress the newly best route. A missing
observation allows a check but cannot justify claiming success. -/
theorem revisit :
    within check warm 1 (slate.filter (keep check warm learned)) = some cached ∧
    within check warm 1 (slate.filter (· != cached)) = some rebuild ∧
    within check unavailable 1 (slate.filter (keep check unavailable learned)) = some cached ∧
    check.test unavailable cached = .unknown := by decide

/-- The compiler now fails first. An earlier, still valid cache
diagnosis suffices to exclude this build even though the reason differs. -/
theorem changed_first_reason :
    let both := fun _ : Need => some false
    check.test both cached = .blocked compiler ∧ skip check both learned cached = true ∧
    [cached, rebuild, inspectSource].filter (keep check both {compiler}) = [inspectSource] := by
  decide

/-- Simultaneous copies can attain the bound. Forgetting the reason
between waves makes all five workers discover it again. -/
theorem five_workers :
    let group : Wave Snapshot Attempt Need := ⟨cold, List.replicate 5 cached, ∅⟩
    let serial : Wave Snapshot Attempt Need := ⟨cold, [cached], ∅⟩
    (run check ∅ [group, group]).failed = 5 ∧
    (run check ∅ (List.replicate 10 serial)).failed = 1 ∧
    (run check ∅ [{group with retire := {cache}}, group]).failed = 10 := by decide

end Example

end Mettapedia.CognitiveArchitecture.RecurringDecision
