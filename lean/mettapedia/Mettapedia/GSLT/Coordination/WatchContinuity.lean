module

public import Mettapedia.GSLT.Coordination.CrashAmbiguity

/-!
One named foreground program, one agent instance. A registration has a
fresh occurrence id and a fixed destination. Local steps are serialized.
Restart means the former service and its owned foreground process have
stopped. Detached grandchildren and two independent owners are outside
this model. An observed process exit retires its registration.
-/
@[expose] public section

namespace Mettapedia.GSLT.Coordination.WatchContinuity
open Mettapedia.GSLT.Coordination.CrashAmbiguity
open Mettapedia.GSLT.Timing.TimeoutUnknown

structure Binding where
  id : Nat
  address : String
  deriving DecidableEq, Repr

structure State where
  registered : Option Binding
  live : List Binding
  ordinary : Nat
  latest : String
  deriving DecidableEq, Repr

inductive Event
  | start (b : Binding)
  | wake
  | restart
  | peer (fromAddr : String)
  | ended (id : Nat)
  | unavailable
  | work

def recover (s : State) : State :=
  if s.live.isEmpty then {s with live := s.registered.toList} else s

def step (s : State) : Event → State
  | .start b => ⟨some b, [b], s.ordinary, s.latest⟩
  | .wake => recover s
  | .restart => {s with live := []}
  | .peer addr => {s with latest := addr}
  | .ended i =>
    if s.registered.map Binding.id = some i then ⟨none, [], s.ordinary, s.latest⟩ else s
  | .unavailable => {s with live := []}
  | .work => {s with ordinary := s.ordinary + 1}

def Valid (s : State) := s.live = [] ∨ s.live = s.registered.toList

theorem preserves (s : State) (h : Valid s) (e : Event) : Valid (step s e) := by
  cases e <;> simp only [step, recover]
  all_goals first | exact h | exact Or.inl rfl | exact Or.inr rfl |
    (split <;> first | exact h | exact Or.inl rfl | exact Or.inr rfl)

/-- A list allows duplicate processes. It is the transition law, rather
than the representation, that excludes them. -/
theorem one_live (s : State) (h : Valid s) (es : List Event) :
    (es.foldl step s).live.length ≤ 1 := by
  induction es generalizing s with
  | nil =>
    change s.live.length ≤ 1
    rcases h with h | h
    · simp [h]
    · rw [h]; cases s.registered <;> simp
  | cons e es ih => exact ih _ (preserves s h e)

theorem recovery_idempotent (s : State) : recover (recover s) = recover s := by
  unfold recover
  split <;> simp_all

theorem restore (s : State) : (step (step s .restart) .wake).live = s.registered.toList := rfl

/-- A late stop for an old id cannot withdraw the replacement. -/
theorem stale_exit (s : State) (b : Binding) (old : Nat) (hne : b.id ≠ old) :
    step (step s (.start b)) (.ended old) = step s (.start b) := by simp [step, hne]

theorem withdrawn (s : State) (b : Binding) :
    (step (step (step (step s (.start b)) (.ended b.id)) .restart) .wake).live = [] := by
  simp [step, recover]

def Unrelated (b : Binding) : Event → Prop
  | .start _ => False
  | .ended id => b.id ≠ id
  | _ => True

theorem fixed_reply (s : State) (b : Binding) (h : s.registered = some b)
    (es : List Event) (ok : ∀ e ∈ es, Unrelated b e) :
    (es.foldl step s).registered = some b := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    · have he := ok e (by simp)
      cases e <;> simp [Unrelated] at he <;> simp [step, recover, h, he]
      split <;> simp [h]
    · exact fun a ha => ok a (by simp [ha])

theorem independent_work (s : State) (es : List Event) :
    (es.foldl step s).ordinary = s.ordinary + (es.filter (fun e => match e with | .work => true | _ => false)).length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp [step, recover]
    all_goals first | omega | (split <;> rfl)

/-- The frozen offer ends at 'through'. A concurrent append belongs
to the next offer even if acknowledgement follows that append. -/
theorem no_lost_suffix {α : Type} (heard offered later : List α) :
    (heard ++ offered ++ later).drop (heard.length + offered.length) = later := by
  rw [← List.length_append, List.drop_left]

theorem commit_at_ack_loses_data :
    let a := ["first"]; let b := ["second"]
    (a ++ b).drop (a ++ b).length ≠ (a ++ b).drop a.length := by decide

/-- The queued record can be identical before and after a receiver reads it.
Specialize the shared crash theorem with the external effect = consumption. -/
theorem acceptance_alone (b : Binding) (judge : Option Binding → Verdict)
    (before : Honest (judge (some b)) ([] : List (Step (Option Binding) Nat)))
    (after : Honest (judge (some b)) [Step.call (D := Option Binding) b.id true]) :
    judge (some b) = .unknown :=
  only_unknown (some b) [] b.id rfl before after

theorem no_receipt_only_retry (b : Binding)
    (retry : Option Binding → List (Step (Option Binding) Nat)) :
    ¬ (settled (some b) retry [] = 1 ∧ settled (some b) retry [.call b.id true] = 1) :=
  no_exactly_once (some b) retry [] b.id

/-- Missing observation admits both outcomes even under bounded delay. -/
theorem missing_report (delay : Nat) (f : Nat × Option Nat → Verdict)
    (h : ∀ c t, SyncCall delay c → Sound (f (view c t)) c t) (s : Nat) :
    f (s, none) = .unknown := timeout_unknown delay f h s

/-- Scheduling by the last speaker can misdirect a reply in just one step. -/
theorem latest_is_not_the_binding (s : State) (b : Binding) (other : String)
    (different : other ≠ b.address) :
    let t := step (step s (.start b)) (.peer other)
    some t.latest ≠ t.registered.map Binding.address := by
  simpa [step] using different

section Scheduling
variable {ι : Type} [DecidableEq ι]

/-- A ready registration waits while others receive service. Each acknowledged
batch takes a place behind the waiter. Rank comparisons need only involve
this waiter, so ties and competing arrivals are allowed. The strict premise
on renewed ranks is essential if timestamps are used. -/
inductive Passed (waiter : ι) : (ι → Nat) → List ι → Prop where
  | nil (rank) : Passed waiter rank []
  | cons {rank : ι → Nat} {a : ι} {rest : List ι} {stamp : Nat}
      (other : a ≠ waiter) (chosen : rank a ≤ rank waiter) (newer : rank waiter < stamp)
      (later : Passed waiter (Function.update rank a stamp) rest) :
      Passed waiter rank (a :: rest)

variable {waiter : ι} {rank : ι → Nat} {served : List ι}

theorem ahead (h : Passed waiter rank served) {x : ι} (hx : x ∈ served) :
    rank x ≤ rank waiter := by
  induction h with
  | nil => simp at hx
  | @cons rank a rest stamp other chosen newer later ih =>
    rcases List.mem_cons.mp hx with rfl | inRest
    · exact chosen
    by_cases same : x = a
    · exact same.symm ▸ chosen
    simpa [Function.update_of_ne same, Function.update_of_ne (Ne.symm other)] using ih inRest

theorem once_per_wait (h : Passed waiter rank served) : served.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons rank a rest stamp other chosen newer later ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro again
    have le := ahead later again
    simp [Function.update_of_ne (Ne.symm other)] at le
    exact (Nat.not_le_of_lt newer) le

/-- Bounded overtaking, conditional on successful acknowledgments.
This is not a time bound on any producer or consumer. -/
theorem bypass_bound (h : Passed waiter rank served) (peers : Finset ι)
    (covered : ∀ i ∈ served, i ∈ peers) : served.length ≤ peers.card := by
  rw [← List.toFinset_card_of_nodup (once_per_wait h)]
  exact Finset.card_le_card fun i hi => covered i (List.mem_toFinset.mp hi)

end Scheduling
end Mettapedia.GSLT.Coordination.WatchContinuity
