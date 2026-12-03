import Mettapedia.Algebra.MemoryCollection

/-! # Atomic replacement of a group in a revision-bound store

A head and its owned rows are one logical value. The concrete implementation
must publish the row edits, head, and receipt in one durable batch, reject ID
collisions, and bind its fingerprint to the complete command. Row IDs in
different logical groups are disjoint. A captured view can run any selector.
-/

namespace Mettapedia.Algebra.MemoryGroupPublication

open MemoryCollection (Record)

structure Group where
  generation : Nat
  metadata : Nat
  rows : Nat → Option Record

structure Store where
  groups : Nat → Group
  personal : Nat → Option Record
  receipts : Nat → Option (Nat × Nat)

structure Command where
  key : Nat
  fingerprint : Nat
  group : Nat
  expected : Nat
  metadata : Nat
  rows : Nat → Option Record

def replacement (c : Command) : Group := ⟨c.expected + 1, c.metadata, c.rows⟩

def install (s : Store) (c : Command) : Store :=
  { s with groups := fun i => if i = c.group then replacement c else s.groups i
           receipts := fun k => if k = c.key then some (c.fingerprint, c.expected + 1) else s.receipts k }

/-- A retry consults its receipt before testing the current generation. -/
def publish (s : Store) (c : Command) : Option (Store × Nat) :=
  match s.receipts c.key with
  | some (digest, answer) => if digest = c.fingerprint then some (s, answer) else none
  | none => if (s.groups c.group).generation = c.expected then some (install s c, c.expected + 1) else none

theorem fresh_publish (s : Store) (c : Command) (fresh : s.receipts c.key = none)
    (current : (s.groups c.group).generation = c.expected) :
    publish s c = some (install s c, c.expected + 1) := by simp [publish, fresh, current]

theorem stale_refused (s : Store) (c : Command) (fresh : s.receipts c.key = none)
    (stale : (s.groups c.group).generation ≠ c.expected) : publish s c = none := by
  simp [publish, fresh, stale]

theorem replay_after_lost_reply (s : Store) (c : Command) :
    publish (install s c) c = some (install s c, c.expected + 1) := by simp [publish, install]

theorem conflicting_replay (s : Store) (c : Command) (digest answer : Nat)
    (prior : s.receipts c.key = some (digest, answer)) (diff : digest ≠ c.fingerprint) :
    publish s c = none := by simp [publish, prior, diff]

theorem complete_group (s : Store) (c : Command) :
    (install s c).groups c.group = replacement c := by simp [install]

theorem other_group_preserved (s : Store) (c : Command) (i : Nat) (other : i ≠ c.group) :
    (install s c).groups i = s.groups i := by simp [install, other]

theorem personal_preserved (s : Store) (c : Command) :
    (install s c).personal = s.personal := rfl

/-- The data supplied to any selector is exactly the newly prepared version. -/
theorem selection_after_publish {α : Type} (select : Group → α) (s : Store) (c : Command) :
    select ((install s c).groups c.group) = select (replacement c) := by rw [complete_group]

/-- Crash cuts of the durable batch. A replayable journal exposes its committed prefix.
This boundary assumes that the storage layer recovers whole transactions. -/
inductive CrashCut | preparing | beforeCommit | afterCommit | afterReply

def recover (cut : CrashCut) (s : Store) (c : Command) : Store :=
  match cut with
  | .preparing | .beforeCommit => s
  | .afterCommit | .afterReply => ((publish s c).map Prod.fst).getD s

/-- The recovered store contains the old group and receipt together, or the
complete replacement and its receipt together, while retaining unrelated writes. -/
theorem crash_old_or_new (cut : CrashCut) (s : Store) (c : Command) :
    recover cut s c = s ∨ recover cut s c = install s c := by
  cases cut <;> simp [recover, publish] <;> split <;> split <;> simp_all

/-- Once another refresh publishes from the same base, a delayed preparer
cannot overwrite it with an older capture under a fresh operation key. -/
theorem late_preparer_refused (s : Store) (first delayed : Command)
    (same : delayed.group = first.group) (base : delayed.expected = first.expected)
    (diff : delayed.key ≠ first.key) (fresh : s.receipts delayed.key = none) :
    publish (install s first) delayed = none := by
  apply stale_refused
  · simp [install, diff, fresh]
  · simp [install, same, replacement, base]

/-- At every byte cut preceding the end marker the reader sees the intact
old version. At the end marker it sees every part of the replacement together.
This describes a reader of whole journal records with an incomplete tail. -/
theorem recovered_group_at_cut (s : Store) (c : Command) (bytes endOfRecord : Nat)
    (fresh : s.receipts c.key = none) (current : (s.groups c.group).generation = c.expected) :
    let r := recover (if bytes < endOfRecord then .beforeCommit else .afterCommit) s c
    (r.groups c.group, r.receipts c.key) =
      if bytes < endOfRecord then (s.groups c.group, none)
      else (replacement c, some (c.fingerprint, c.expected + 1)) := by
  by_cases cut : bytes < endOfRecord
  · simp [cut, recover, fresh]
  · simp [cut, recover, fresh_publish s c fresh current, install]

/-- Preparation may fail. Its failure leaves the captured group observable. -/
def refresh (s : Store) (prepared : Option Command) : Store :=
  match prepared with
  | none => s
  | some c => ((publish s c).map Prod.fst).getD s

theorem failed_prepare_preserves (s : Store) : refresh s none = s := rfl

/-- Deleting the previous rows before preparation has a different observation
on failure as soon as the old group contains one record. -/
theorem deletion_before_failure_loses_row (s : Store) (g i : Nat) (r : Record)
    (present : (s.groups g).rows i = some r) :
    (fun _ : Nat => (none : Option Record)) i ≠ ((refresh s none).groups g).rows i := by
  rw [failed_prepare_preserves, present]
  simp

/-- Physical occurrence edits of a revision-bound projection. Nonmatching
rows retain their source positions without an embedding. -/
inductive SlotEdit (α : Type) where
  | append (row : Option α)
  | erase (position : Nat)

def SlotEdit.map (f : α → β) : SlotEdit α → SlotEdit β
  | .append row => .append (row.map f)
  | .erase i => .erase i

/-- An ordered source closes the gap. An unordered source fills it with its
last occurrence. The owner admits only existing positions. -/
def editSlots (ordered : Bool) (slots : List (Option α)) : SlotEdit α → List (Option α)
  | .append row => slots ++ [row]
  | .erase i =>
    if i < slots.length then
      if ordered then slots.take i ++ slots.drop (i+1)
      else match slots.getLast? with
        | some last => (slots.set i last).dropLast
        | none => slots
    else slots

theorem prepared_edit (f : α → β) (ordered : Bool) (slots : List (Option α)) (e : SlotEdit α) :
    (editSlots ordered slots e).map (Option.map f) =
      editSlots ordered (slots.map (Option.map f)) (e.map f) := by
  cases e with
  | append row => simp [editSlots, SlotEdit.map]
  | erase i =>
    by_cases valid : i < slots.length
    · cases ordered <;> cases h : slots.getLast? <;> simp [editSlots, SlotEdit.map, valid, h]
    · simp [editSlots, SlotEdit.map, valid]

/-- Every consumer sees the same ordered occurrences as a fresh preparation
after a contiguous series of committed edits. This includes duplicate rows. -/
theorem prepared_edits (f : α → β) (ordered : Bool) (slots : List (Option α))
    (edits : List (SlotEdit α)) :
    (edits.foldl (editSlots ordered) slots).map (Option.map f) =
      (edits.map (SlotEdit.map f)).foldl (editSlots ordered) (slots.map (Option.map f)) := by
  induction edits generalizing slots with
  | nil => rfl
  | cons e rest ih => simpa only [List.foldl_cons, List.map_cons, prepared_edit] using ih (editSlots ordered slots e)

end Mettapedia.Algebra.MemoryGroupPublication
