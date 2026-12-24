module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses
public import Mettapedia.Languages.Erlang.ReceiveTimeout

/-!
# Erlang's receive keeps the laws of interaction

An Erlang process holds its messages, in the order in which they came, and the receive that it is in. Two step
relations of the model, each with what its steps take and make:

* **one `receive ... after`** (`receiving`): the first look, the sleep in which messages come and time passes, and the
  answer (`ReceiveTimeout.first`, `Waiting.happens`, `Awake`; `receiving_step_iff`);
* **a loop of receives**, a server (`serving`): messages come, and the receive takes one (`Mailbox.selectFirst`;
  `serving_step_iff`).

What a step takes was there, what it doesn't take stays, and what came is there, so both meet all conditions on what
steps do (`receiving_exact`, `serving_exact`), and wherever a message is accepted, one is received
(`receiving_answers`, `serving_answers`). So

* a receive is answered once, by one message or by its time, and never by both (`answered_once`): an answer and a timeout
  that cancels the wait exclude each other;
* one receive takes one message and leaves the others (`takes_one`, `one_receive`);
* of a receive with several patterns only the one whose message is there goes on (`receives_what_is_there`);
* with the limit zero it gives up only if none of its messages is accepted (`gives_up_at_once_only_if_none`). With
  another limit it may give up beside such a message (`may_give_up_beside_a_message`);
* a server receives each message that it accepts once, and leaves the others (`server_receives_all`).

**Where it differs**: which message is received isn't open. It is the oldest of those that are accepted
(`receives_the_oldest`), so of two of them the younger can't be the first (`younger_waits`, `not_open`), whereas in the rho calculus and
in Constraint Handling Rules either can be the one (`RhoCommunication.every_pair`, `ConstraintHandlingRules.either_item`).

Erlang/OTP reference manual, *Expressions*, section Receive. This is a model of the language and not of the runtime
system's code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.ErlangReceive

open Interaction
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.Mailbox (selectFirst selectFirst_none_iff selectFirst_of_first selectFirst_some_iff)
open Mettapedia.Languages.Erlang.ReceiveTimeout
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

/-! ## Messages, a receive, and what is done with them -/

/-- What a process holds: messages, and the receive that it is in. -/
inductive Held (α : Type u) where
  | message (value : α)
  | receive
  deriving DecidableEq

variable {α : Type u} {β : Type v}

/-- The messages of a queue, without their order. -/
def held (queue : List α) : Multiset (Held α) := (queue.map Held.message : List (Held α))

@[simp] theorem held_append (first second : List α) : held (first ++ second) = held first + held second := by
  simp [held, ← Multiset.coe_add]

@[simp] theorem held_cons (value : α) (queue : List α) : held (value :: queue) = Held.message value ::ₘ held queue := rfl

@[simp] theorem held_nil : held ([] : List α) = 0 := rfl

theorem held_middle (before after : List α) (value : α) :
    held (before ++ value :: after) = Held.message value ::ₘ held (before ++ after) := by
  rw [held_append, held_cons, held_append, Multiset.add_cons]

theorem receive_not_held (queue : List α) : Held.receive ∉ held queue := fun member => by
  obtain ⟨_, _, same⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
  cases same

theorem message_mem_held {queue : List α} {value : α} : Held.message value ∈ held queue ↔ value ∈ queue := by
  simp [held]

/-- The held thing is a message. -/
def IsMessage : Held α → Prop
  | .message _ => True
  | .receive => False

instance : DecidablePred (IsMessage (α := α))
  | .message _ => isTrue trivial
  | .receive => isFalse id

/-- The held thing is the receive. -/
def IsReceive : Held α → Prop
  | .message _ => False
  | .receive => True

instance : DecidablePred (IsReceive (α := α))
  | .message _ => isFalse id
  | .receive => isTrue trivial

/-- The held thing is a message that the receive accepts. -/
def Accepted (select : α → Option β) : Held α → Prop
  | .message value => (select value).isSome
  | .receive => False

instance (select : α → Option β) : DecidablePred (Accepted select)
  | .message value => inferInstanceAs (Decidable ((select value).isSome = true))
  | .receive => isFalse id

variable (select : α → Option β)

/-- A message comes. -/
def arrives (value : α) : Rule (Held α) := ⟨0, 0, {.message value}, fun _ => false⟩

/-- The receive is answered by a message, and both are gone. -/
def receives (value : α) : Rule (Held α) := ⟨{.receive, .message value}, 0, 0, fun _ => false⟩

/-- The receive ends without a message. -/
def givesUp : Rule (Held α) := ⟨{.receive}, 0, 0, fun _ => false⟩

/-- The receive ends without a message, because there is none that it accepts. -/
def givesUpAtOnce : Rule (Held α) := ⟨{.receive}, 0, 0, fun x => decide (Accepted select x)⟩

/-- A message is received by a process that goes on receiving. -/
def servesOne (value : α) : Rule (Held α) := ⟨{.message value}, {.receive}, 0, fun _ => false⟩

section Counts

variable (value : α)

theorem receives_take : (receives value).take = Held.receive ::ₘ Held.message value ::ₘ 0 := rfl

theorem messages_received : (receives value).take.countP IsMessage = 1 := by
  rw [receives_take, Multiset.countP_cons_of_neg _ id, Multiset.countP_cons_of_pos _ trivial, Multiset.countP_zero]

theorem receives_received : (receives value).take.countP IsReceive = 1 := by
  rw [receives_take, Multiset.countP_cons_of_pos _ trivial, Multiset.countP_cons_of_neg _ id, Multiset.countP_zero]

theorem accepted_received {select : α → Option β} (accepts : (select value).isSome) :
    (receives value).take.countP (Accepted select) = 1 := by
  have message : Accepted select (.message value) := accepts
  rw [receives_take, Multiset.countP_cons_of_neg _ id, Multiset.countP_cons_of_pos _ message, Multiset.countP_zero]

theorem accepted_none {queue : List α} (none : ∀ value ∈ queue, select value = none) :
    (held queue).countP (Accepted select) = 0 := by
  refine Multiset.countP_eq_zero.mpr fun x member taken => ?_
  cases x with
  | receive => exact taken
  | message value => simp [Accepted, none value (message_mem_held.mp member)] at taken

end Counts

/-! ## One receive with a time limit -/

/-- A process before the first look of its receive, asleep in it, and after it. -/
inductive Process (α : Type u) (β : Type v) where
  | looks (limit : ℕ) (queue : List α)
  | sleeps (waiting : Waiting α)
  | done (answer : Answer α β)

/-- What the process holds. -/
def Process.holds : Process α β → Multiset (Held α)
  | .looks _ queue => .receive ::ₘ held queue
  | .sleeps waiting => .receive ::ₘ held waiting.queue
  | .done (.received _ queue) => held queue
  | .done (.timedOut queue) => held queue

/-- **How a receive goes on**, in the words of the model: the first look, what happens to a sleeping process, and the
permitted answers when it runs again. -/
inductive Goes : Process α β → Process α β → Prop
  | answers {limit : ℕ} {queue : List α} {answer : Answer α β} (look : first select limit queue = .inl answer) :
      Goes (.looks limit queue) (.done answer)
  | fallsAsleep {limit : ℕ} {queue : List α} {waiting : Waiting α} (look : first select limit queue = .inr waiting) :
      Goes (.looks limit queue) (.sleeps waiting)
  | happens (waiting : Waiting α) (happening : Happening α) : Goes (.sleeps waiting) (.sleeps (waiting.happens happening))
  | wakes {waiting : Waiting α} {answer : Answer α β} (awake : Awake select waiting answer) :
      Goes (.sleeps waiting) (.done answer)

/-- The same steps with what they take and make. -/
inductive GoesBy : Process α β → Rule (Held α) → Process α β → Prop
  | receivesAtOnce {limit : ℕ} {queue before after : List α} {value : α} {result : β}
      (split : queue = before ++ value :: after) (skipped : ∀ prior ∈ before, select prior = none)
      (accepts : select value = some result) :
      GoesBy (.looks limit queue) (receives value) (.done (.received result (before ++ after)))
  | givesUpAtOnce {queue : List α} (nothing : ∀ value ∈ queue, select value = none) :
      GoesBy (.looks 0 queue) (givesUpAtOnce select) (.done (.timedOut queue))
  | fallsAsleep {limit : ℕ} {queue : List α} (later : limit ≠ 0) (nothing : ∀ value ∈ queue, select value = none) :
      GoesBy (.looks limit queue) silent (.sleeps ⟨queue, limit⟩)
  | arrives (waiting : Waiting α) (value : α) :
      GoesBy (.sleeps waiting) (arrives value) (.sleeps (waiting.happens (.message value)))
  | time (waiting : Waiting α) : GoesBy (.sleeps waiting) silent (.sleeps (waiting.happens .tick))
  | receives {waiting : Waiting α} {before after : List α} {value : α} {result : β}
      (split : waiting.queue = before ++ value :: after) (skipped : ∀ prior ∈ before, select prior = none)
      (accepts : select value = some result) :
      GoesBy (.sleeps waiting) (receives value) (.done (.received result (before ++ after)))
  | givesUp {waiting : Waiting α} (ended : waiting.left = 0) :
      GoesBy (.sleeps waiting) givesUp (.done (.timedOut waiting.queue))

/-- A process in one receive with a time limit. -/
def receiving : Interaction (Process α β) (Held α) where
  holds := Process.holds
  Step := GoesBy select

variable {select}

/-- **Its steps are the model's.** -/
theorem receiving_step_iff {before after : Process α β} :
    Goes select before after ↔ ∃ ρ, (receiving select).Step before ρ after := by
  constructor
  · rintro (⟨look⟩ | ⟨look⟩ | ⟨waiting, happening⟩ | ⟨awake⟩)
    · rename_i limit queue answer
      unfold first at look
      split at look
      · rename_i result rest selected
        cases look
        obtain ⟨before, value, after, split, accepts, skipped, rfl⟩ := selectFirst_some_iff.mp selected
        exact ⟨_, .receivesAtOnce split skipped accepts⟩
      · rename_i nothing
        split at look
        · cases look
          exact ⟨_, .givesUpAtOnce ((selectFirst_none_iff select queue).mp nothing)⟩
        · cases look
    · obtain ⟨rfl, later, nothing⟩ := first_sleeps look
      exact ⟨_, .fallsAsleep later nothing⟩
    · cases happening with
      | message value => exact ⟨_, .arrives waiting value⟩
      | tick => exact ⟨_, .time waiting⟩
    · cases awake with
      | message selected =>
          obtain ⟨before, value, after, split, accepts, skipped, rfl⟩ := selectFirst_some_iff.mp selected
          exact ⟨_, .receives split skipped accepts⟩
      | time ended => exact ⟨_, .givesUp ended⟩
  · rintro ⟨_, step⟩
    cases step with
    | receivesAtOnce split skipped accepts =>
        exact .answers (first_received (by rw [split]; exact selectFirst_of_first skipped accepts) _)
    | @givesUpAtOnce queue nothing =>
        refine .answers ?_
        rw [first_zero, (selectFirst_none_iff select queue).mpr nothing]
    | @fallsAsleep limit queue later nothing =>
        refine .fallsAsleep ?_
        obtain ⟨left, rfl⟩ := Nat.exists_eq_succ_of_ne_zero later
        simp [first, (selectFirst_none_iff select queue).mpr nothing]
    | arrives waiting value => exact .happens waiting (.message value)
    | time waiting => exact .happens waiting .tick
    | receives split skipped accepts =>
        exact .wakes (.message (by rw [split]; exact selectFirst_of_first skipped accepts))
    | givesUp ended => exact .wakes (.time ended)

section Decided

variable [DecidableEq α]

theorem receives_exactly (before after : List α) (value : α) :
    (receives value).Enabled (.receive ::ₘ held (before ++ value :: after)) ∧
      held (before ++ after) = (receives value).result (.receive ::ₘ held (before ++ value :: after)) := by
  rw [held_middle]
  refine ⟨⟨?_, fun _ _ => rfl⟩, ?_⟩
  · change (Held.receive ::ₘ Held.message value ::ₘ 0) + 0 ≤ _
    rw [add_zero]
    exact (Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr (Multiset.zero_le _))
  · change _ = _ - (Held.receive ::ₘ Held.message value ::ₘ 0) + 0
    rw [Multiset.sub_cons, Multiset.erase_cons_head, Multiset.sub_cons, Multiset.erase_cons_head, tsub_zero, add_zero]

theorem ends_exactly {ρ : Rule (Held α)} (queue : List α) (take : ρ.take = {.receive}) (keep : ρ.keep = 0)
    (make : ρ.make = 0) (none : ∀ x ∈ held queue, ρ.closed x = false) :
    ρ.Enabled (.receive ::ₘ held queue) ∧ held queue = ρ.result (.receive ::ₘ held queue) := by
  rw [Rule.Enabled, Rule.result, Rule.redex, take, keep, make, add_zero, add_zero, Multiset.sub_singleton,
    Multiset.erase_cons_head]
  exact ⟨⟨Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _), none⟩, rfl⟩

theorem silent_exactly (there : Multiset (Held α)) : silent.Enabled there ∧ there = silent.result there :=
  ⟨⟨Multiset.zero_le _, fun _ _ => rfl⟩, by
    change _ = there - 0 + 0
    rw [tsub_zero, add_zero]⟩

theorem arrives_exactly (queue : List α) (value : α) : (arrives value).Enabled (.receive ::ₘ held queue) ∧
    .receive ::ₘ held (queue ++ [value]) = (arrives value).result (.receive ::ₘ held queue) := by
  refine ⟨⟨Multiset.zero_le _, fun _ _ => rfl⟩, ?_⟩
  change _ = (.receive ::ₘ held queue) - 0 + {.message value}
  rw [tsub_zero, held_append, Multiset.cons_add]
  rfl

/-- **Each step does to the messages and the receive what its rule says.** -/
theorem receiving_exact : (receiving select).Exact := by
  intro before ρ after step
  cases step with
  | receivesAtOnce split skipped accepts => subst split; exact receives_exactly _ _ _
  | @givesUpAtOnce queue nothing =>
      refine ends_exactly queue rfl rfl rfl fun x member => ?_
      cases x with
      | receive => exact decide_eq_false id
      | message value => simp [ErlangReceive.givesUpAtOnce, Accepted, nothing value (message_mem_held.mp member)]
  | fallsAsleep later nothing => exact silent_exactly _
  | arrives waiting value => exact arrives_exactly _ _
  | time waiting => exact silent_exactly _
  | @receives waiting front back value result split skipped accepts =>
      obtain ⟨queue, left⟩ := waiting
      cases split
      exact receives_exactly _ _ _
  | givesUp ended => exact ends_exactly _ rfl rfl rfl fun _ _ => rfl

omit [DecidableEq α] in
theorem one_receive_held (process : Process α β) : ((receiving select).holds process).countP IsReceive ≤ 1 := by
  have none : ∀ queue : List α, (held queue).countP IsReceive = 0 := fun queue =>
    Multiset.countP_eq_zero.mpr fun x member receive => by
      cases x with
      | receive => exact receive_not_held queue member
      | message _ => exact receive
  cases process with
  | looks _ queue =>
      change Multiset.countP IsReceive (Held.receive ::ₘ held queue) ≤ 1
      rw [Multiset.countP_cons_of_pos _ trivial, none]
  | sleeps waiting =>
      change Multiset.countP IsReceive (Held.receive ::ₘ held waiting.queue) ≤ 1
      rw [Multiset.countP_cons_of_pos _ trivial, none]
  | done answer => cases answer <;> exact (none _).le.trans (Nat.zero_le _)

omit [DecidableEq α] in
theorem no_new_receive {before after : Process α β} {ρ : Rule (Held α)} (step : (receiving select).Step before ρ after) :
    ¬ Makes IsReceive ρ := by
  rintro ⟨x, member, receive⟩
  cases step with
  | arrives waiting value =>
      cases Multiset.mem_singleton.mp member
      exact receive
  | _ => exact Multiset.notMem_zero _ member

/-- **A receive is answered once**: by one message or by the end of its time, and never by both. -/
theorem answered_once {before after : Process α β} {steps : List (Rule (Held α))}
    (run : (receiving select).Run before steps after) :
    steps.Pairwise fun ρ ρ' => ¬ (Takes IsReceive ρ ∧ Takes IsReceive ρ') :=
  (receiving_exact.spends IsReceive).one_taker run (one_receive_held before) fun ρ member => by
    obtain ⟨_, _, step⟩ := run.step_of_mem member
    exact no_new_receive step

/-- **It takes at most one message, and the others stay**: whatever was there and came is there afterwards, but for one. -/
theorem takes_one {before after : Process α β} {steps : List (Rule (Held α))}
    (run : (receiving select).Run before steps after) :
    taken IsMessage steps ≤ 1 ∧ ((receiving select).holds before).countP IsMessage + made IsMessage steps ≤
      ((receiving select).holds after).countP IsMessage + 1 := by
  have each : ∀ ρ ∈ steps, ρ.take.countP IsMessage ≤ ρ.take.countP IsReceive := by
    intro ρ member
    obtain ⟨_, _, step⟩ := run.step_of_mem member
    cases step with
    | receivesAtOnce _ _ _ | receives _ _ _ => rw [messages_received, receives_received]
    | givesUpAtOnce _ | givesUp _ =>
        change Multiset.countP IsMessage (Held.receive ::ₘ 0) ≤ _
        rw [Multiset.countP_cons_of_neg _ id, Multiset.countP_zero]
        exact Nat.zero_le _
    | fallsAsleep _ _ | arrives _ _ | time _ => exact Nat.le_refl _
  have none : made IsReceive steps = 0 := made_eq_zero_iff.mpr fun ρ member => by
    obtain ⟨_, _, step⟩ := run.step_of_mem member
    exact no_new_receive step
  have stay := passed_over_stay (receiving_exact.leaves IsMessage) (receiving_exact.spends IsReceive) run each
  have fewer : taken IsMessage steps ≤ taken IsReceive steps := taken_le_of_forall each
  have spent := (receiving_exact.spends IsReceive).run run
  have one := one_receive_held (select := select) before
  omega

/-- The receive gets a message that it accepts. -/
def Receives (select : α → Option β) (ρ : Rule (Held α)) : Prop := ∃ value, (select value).isSome ∧ ρ = receives value

/-- **Where a message is accepted, one is received.** -/
theorem receiving_answers : (receiving select).Answers (Receives select) := by
  rintro process _ ⟨value, accepts, rfl⟩ ready
  have there : ∀ x ∈ (receives value).redex, x ∈ (receiving select).holds process := fun x member =>
    Multiset.mem_of_le ready.1 member
  have both : (receives value).redex = Held.receive ::ₘ Held.message value ::ₘ 0 := add_zero _
  have waits := there .receive (by simp [both])
  have message := there (.message value) (by simp [both])
  have found : ∀ queue : List α, value ∈ queue → ∃ before value' after result, queue = before ++ value' :: after ∧
      (∀ prior ∈ before, select prior = none) ∧ select value' = some result := by
    intro queue member
    cases selected : selectFirst select queue with
    | none => simp [(selectFirst_none_iff select queue).mp selected value member] at accepts
    | some pair =>
        obtain ⟨before, value', after, split, accepts', skipped, _⟩ := selectFirst_some_iff.mp selected
        exact ⟨before, value', after, pair.1, split, skipped, accepts'⟩
  cases process with
  | looks limit queue =>
      obtain ⟨before, value', after, result, split, skipped, accepts'⟩ :=
        found queue (message_mem_held.mp ((Multiset.mem_cons.mp message).resolve_left (by simp)))
      exact ⟨_, _, ⟨value', by rw [accepts']; rfl, rfl⟩, .receivesAtOnce split skipped accepts'⟩
  | sleeps waiting =>
      obtain ⟨before, value', after, result, split, skipped, accepts'⟩ :=
        found waiting.queue (message_mem_held.mp ((Multiset.mem_cons.mp message).resolve_left (by simp)))
      exact ⟨_, _, ⟨value', by rw [accepts']; rfl, rfl⟩, .receives split skipped accepts'⟩
  | done answer => cases answer <;> exact absurd waits (receive_not_held _)

/-- **One receive, and something that it accepts: it gets exactly one message, and the others stay.** Its time doesn't end
the wait in this run, and at the end nothing is left to receive or nobody who receives. -/
theorem one_receive {before after : Process α β} {steps : List (Rule (Held α))}
    (run : (receiving select).Run before steps after) (waits : .receive ∈ (receiving select).holds before)
    (patient : ∀ ρ ∈ steps, ρ ≠ givesUp ∧ ρ ≠ givesUpAtOnce select)
    (rest : ∀ σ u, Receives select σ → ¬ (receiving select).Step after σ u)
    (something : 1 ≤ ((receiving select).holds before).countP (Accepted select) + made (Accepted select) steps) :
    taken IsReceive steps = 1 ∧ ((receiving select).holds after).countP (Accepted select) + 1 =
      ((receiving select).holds before).countP (Accepted select) + made (Accepted select) steps := by
  have pairs : ∀ ρ ∈ steps, ρ.take.countP (Accepted select) = ρ.take.countP IsReceive := by
    intro ρ member
    obtain ⟨_, _, step⟩ := run.step_of_mem member
    cases step with
    | receivesAtOnce _ _ accepts | receives _ _ accepts =>
        rw [accepted_received _ (by rw [accepts]; rfl), receives_received]
    | givesUpAtOnce _ => exact absurd rfl (patient _ member).2
    | givesUp _ => exact absurd rfl (patient _ member).1
    | fallsAsleep _ _ | arrives _ _ | time _ => rfl
  have ends := receiving_answers.at_rest (p := Accepted select) (q := IsReceive) rest
    fun m there message r there' receive => by
      cases m with
      | receive => exact message.elim
      | message value =>
          cases r with
          | message _ => exact receive.elim
          | receive =>
              refine ⟨_, ⟨value, message, rfl⟩, ?_, fun _ _ => rfl⟩
              change (Held.receive ::ₘ Held.message value ::ₘ 0) + 0 ≤ _
              rw [add_zero]
              exact (Multiset.le_iff_subset (by simp)).mpr fun y member => by
                rcases Multiset.mem_cons.mp member with rfl | member
                · exact there'
                · rwa [Multiset.mem_singleton.mp member]
  have one : ((receiving select).holds before).countP IsReceive + made IsReceive steps = 1 := by
    have none : made IsReceive steps = 0 := made_eq_zero_iff.mpr fun ρ member => by
      obtain ⟨_, _, step⟩ := run.step_of_mem member
      exact no_new_receive step
    have few := one_receive_held (select := select) before
    have there := Multiset.countP_pos (p := IsReceive).mpr ⟨_, waits, trivial⟩
    omega
  exact one_receiver (receiving_exact.spends _) (receiving_exact.leaves _) (receiving_exact.spends _)
    (receiving_exact.leaves _) run pairs ends one something

/-- **A receive with several patterns goes on with what is there.** `select` says which clause accepts a message, and what
comes of it. If one message is there that some clause accepts, and every other message that some clause would accept is
missing, then that one is received, and no other. -/
theorem receives_what_is_there {process : Process α β} {value : α} (waits : .receive ∈ (receiving select).holds process)
    (there : .message value ∈ (receiving select).holds process) (accepts : (select value).isSome)
    (others : ∀ value', (select value').isSome → value' ≠ value → .message value' ∉ (receiving select).holds process) :
    (∃ after, (receiving select).Step process (receives value) after) ∧
      ∀ σ after, Receives select σ → (receiving select).Step process σ after → σ = receives value := by
  refine only_alternative receiving_answers receiving_exact.finds ⟨value, accepts, rfl⟩ ⟨?_, fun _ _ => rfl⟩
    fun σ ⟨value', accepts', same⟩ differ => ⟨.message value', ?_, others value' accepts' ?_⟩
  · change (Held.receive ::ₘ Held.message value ::ₘ 0) + 0 ≤ _
    rw [add_zero]
    exact (Multiset.le_iff_subset (by simp)).mpr fun y member => by
      rcases Multiset.mem_cons.mp member with rfl | member
      · exact waits
      · rwa [Multiset.mem_singleton.mp member]
  · rw [same]
    change _ ∈ (Held.receive ::ₘ Held.message value' ::ₘ 0) + 0
    simp
  · rintro rfl
    exact differ same

omit [DecidableEq α] in
/-- **With the limit zero it gives up only if none of its messages is accepted.** The first look is one step. -/
theorem gives_up_at_once_only_if_none {queue : List α} {after : Process α β} {ρ : Rule (Held α)}
    (step : (receiving select).Step (.looks 0 queue) ρ after) :
    (∃ value ∈ queue, (select value).isSome ∧ ρ = receives value) ∨
      (ρ = givesUpAtOnce select ∧ ∀ value ∈ queue, select value = none) := by
  cases step with
  | receivesAtOnce split _ accepts =>
      exact Or.inl ⟨_, by rw [split]; simp, by rw [accepts]; rfl, rfl⟩
  | givesUpAtOnce nothing => exact Or.inr ⟨rfl, nothing⟩
  | fallsAsleep later _ => exact absurd rfl later

omit [DecidableEq α] in
/-- **With another limit it may give up beside a message that it accepts**: when both are there before the process runs
again, either answer is permitted. -/
theorem may_give_up_beside_a_message {waiting : Waiting α} (ended : waiting.left = 0)
    (accepts : ∃ value ∈ waiting.queue, (select value).isSome) :
    (receiving select).Step (.sleeps waiting) givesUp (.done (.timedOut waiting.queue)) ∧
      ∃ value after, (receiving select).Step (.sleeps waiting) (receives value) after := by
  refine ⟨.givesUp ended, ?_⟩
  obtain ⟨value, member, accepts⟩ := accepts
  cases selected : selectFirst select waiting.queue with
  | none => simp [(selectFirst_none_iff select waiting.queue).mp selected value member] at accepts
  | some pair =>
      obtain ⟨before, value', after, split, accepts', skipped, _⟩ := selectFirst_some_iff.mp selected
      exact ⟨value', _, .receives split skipped accepts'⟩

end Decided

/-! ## A server -/

/-- **A process that receives in a loop**: messages come, and the receive takes the first that it accepts and is there for
the next. -/
inductive Serves (select : α → Option β) : List α → Rule (Held α) → List α → Prop
  | arrives (queue : List α) (value : α) : Serves select queue (arrives value) (queue ++ [value])
  | serves {before after : List α} {value : α} (skipped : ∀ prior ∈ before, select prior = none)
      (accepts : (select value).isSome) : Serves select (before ++ value :: after) (servesOne value) (before ++ after)

def serving (select : α → Option β) : Interaction (List α) (Held α) where
  holds queue := .receive ::ₘ held queue
  Step := Serves select

/-- **Its steps are**: a message comes to the end of the queue, or the receive of the model takes one. -/
theorem serving_step_iff {before after : List α} :
    (∃ ρ, (serving select).Step before ρ after) ↔
      (∃ value, after = before ++ [value]) ∨ ∃ result, selectFirst select before = some (result, after) := by
  constructor
  · rintro ⟨_, ⟨queue, value⟩ | ⟨skipped, accepts⟩⟩
    · exact Or.inl ⟨_, rfl⟩
    · obtain ⟨result, accepts⟩ := Option.isSome_iff_exists.mp accepts
      exact Or.inr ⟨result, selectFirst_of_first skipped accepts⟩
  · rintro (⟨value, rfl⟩ | ⟨result, selected⟩)
    · exact ⟨_, .arrives before value⟩
    · obtain ⟨front, value, back, rfl, accepts, skipped, rfl⟩ := selectFirst_some_iff.mp selected
      exact ⟨_, .serves skipped (by rw [accepts]; rfl)⟩

variable [DecidableEq α]

theorem serving_exact : (serving select).Exact := by
  intro before ρ after step
  cases step with
  | arrives value => exact arrives_exactly _ _
  | @serves front back value skipped accepts =>
      have whole : (serving select).holds (front ++ value :: back) =
          .message value ::ₘ .receive ::ₘ held (front ++ back) := by
        change (.receive ::ₘ held (front ++ value :: back)) = _
        rw [held_middle, Multiset.cons_swap]
      rw [whole]
      refine ⟨⟨?_, fun _ _ => rfl⟩, ?_⟩
      · change (Held.message value ::ₘ Held.receive ::ₘ 0) ≤ _
        exact (Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr (Multiset.zero_le _))
      · change (.receive ::ₘ held (front ++ back)) =
          (.message value ::ₘ .receive ::ₘ held (front ++ back)) - ({.message value} : Multiset (Held α)) + 0
        rw [Multiset.sub_singleton, Multiset.erase_cons_head, add_zero]

/-- The server gets a message that it accepts. -/
def ServesSome (select : α → Option β) (ρ : Rule (Held α)) : Prop := ∃ value, (select value).isSome ∧ ρ = servesOne value

theorem serving_answers : (serving select).Answers (ServesSome select) := by
  rintro queue _ ⟨value, accepts, rfl⟩ ready
  have message : Held.message value ∈ Held.receive ::ₘ held queue := Multiset.mem_of_le ready.1 (by
    change _ ∈ Held.message value ::ₘ Held.receive ::ₘ 0
    simp)
  have member := message_mem_held.mp ((Multiset.mem_cons.mp message).resolve_left (by simp))
  cases selected : selectFirst select queue with
  | none => simp [(selectFirst_none_iff select queue).mp selected value member] at accepts
  | some pair =>
      obtain ⟨before, value', after, rfl, accepts', skipped, _⟩ := selectFirst_some_iff.mp selected
      exact ⟨_, _, ⟨value', by rw [accepts']; rfl, rfl⟩, .serves skipped (by rw [accepts']; rfl)⟩

/-- **A server receives every message that it accepts, each once**: in every run after which it cannot receive any more, it
received as many as were there and came. No other message was taken. -/
theorem server_receives_all {before after : List α} {steps : List (Rule (Held α))}
    (run : (serving select).Run before steps after) (rest : selectFirst select after = none) :
    taken (Accepted select) steps =
        ((serving select).holds before).countP (Accepted select) + made (Accepted select) steps ∧
      taken (fun x => ¬ Accepted select x) steps = 0 := by
  constructor
  · have there : Held.receive ∈ Held.receive ::ₘ held before := Multiset.mem_cons_self _ _
    refine (server_serves_all (r := .receive) (serving_exact.spends _) (serving_exact.leaves _)
      (serving_exact.leaves _) run there (fun ρ member takes => ?_) fun _ => ?_).2
    · obtain ⟨_, _, step⟩ := run.step_of_mem member
      cases step with
      | arrives _ _ => exact Multiset.notMem_zero _ takes
      | serves _ _ => cases Multiset.mem_singleton.mp takes
    · change Multiset.countP (Accepted select) (Held.receive ::ₘ held after) = 0
      rw [Multiset.countP_cons_of_neg _ id, accepted_none select ((selectFirst_none_iff select after).mp rest)]
  · refine taken_eq_zero_iff.mpr fun ρ member ⟨x, inside, refused⟩ => ?_
    obtain ⟨_, _, step⟩ := run.step_of_mem member
    cases step with
    | arrives _ _ => exact Multiset.notMem_zero _ inside
    | serves _ accepts =>
        rw [Multiset.mem_singleton.mp inside] at refused
        exact refused accepts

/-! ## The oldest first -/

omit [DecidableEq α] in
/-- **The message that is received is the oldest of those that are accepted**: all before it are not, and they keep their
places. -/
theorem receives_the_oldest {before after : List α} {value : α} (step : (serving select).Step before (servesOne value) after) :
    ∃ front back, before = front ++ value :: back ∧ after = front ++ back ∧ (select value).isSome ∧
      ∀ prior ∈ front, select prior = none := by
  generalize shape : servesOne value = ρ at step
  cases step with
  | arrives value' =>
      have := congrArg (fun ρ : Rule (Held α) => ρ.take) shape
      exact absurd this (Multiset.singleton_ne_zero _)
  | @serves front back value' skipped accepts =>
      have same : ({.message value} : Multiset (Held α)) = {.message value'} := congrArg (fun ρ => ρ.take) shape
      cases Multiset.singleton_inj.mp same
      exact ⟨front, back, rfl, rfl, accepts, skipped⟩

omit [DecidableEq α] in
/-- The younger of two messages that are accepted can't be the first. -/
theorem younger_waits {older younger : α} (accepts : (select older).isSome) (differ : younger ≠ older) (after : List α) :
    ¬ (serving select).Step [older, younger] (servesOne younger) after := fun step => by
  obtain ⟨front, back, split, _, _, skipped⟩ := receives_the_oldest step
  cases front with
  | nil => exact differ (List.cons.inj split).1.symm
  | cons head tail =>
      have := skipped head List.mem_cons_self
      rw [← (List.cons.inj split).1] at this
      simp [this] at accepts

/-- **So the choice isn't open** for a receive that accepts two different messages: it answers, but not each of the rules
that are enabled has its step. -/
theorem not_open {older younger : α} (accepts : (select older).isSome) (accepts' : (select younger).isSome)
    (differ : younger ≠ older) : ¬ (serving select).Open (ServesSome select) := by
  intro possible
  obtain ⟨after, step⟩ := possible (s := [older, younger]) ⟨younger, accepts', rfl⟩ (by
    refine ⟨?_, fun _ _ => rfl⟩
    change (Held.message younger ::ₘ Held.receive ::ₘ 0) ≤
      Held.receive ::ₘ Held.message older ::ₘ Held.message younger ::ₘ 0
    refine (Multiset.le_iff_subset (by simp)).mpr fun x member => ?_
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member ⊢
    tauto)
  exact younger_waits accepts differ after step

#print axioms receiving_step_iff
#print axioms receiving_exact
#print axioms receiving_answers
#print axioms answered_once
#print axioms takes_one
#print axioms one_receive
#print axioms receives_what_is_there
#print axioms gives_up_at_once_only_if_none
#print axioms may_give_up_beside_a_message
#print axioms serving_step_iff
#print axioms serving_exact
#print axioms serving_answers
#print axioms server_receives_all
#print axioms receives_the_oldest
#print axioms not_open

end Mettapedia.GSLT.Coordination.InteractionLaws.ErlangReceive
