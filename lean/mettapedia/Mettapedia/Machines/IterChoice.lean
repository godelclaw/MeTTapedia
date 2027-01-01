module

public import Mettapedia.GSLT.Scope.LabelledBisimulation
public import Mettapedia.Machines.IterController

/-!
# Which choices belong to Iter?

In this model a replay harness selects the next reply. An external
provider may return something else. Both have the same transitions
labelled by delivered replies, including the same retries. Only replay
can guarantee a dispatch request. What matters is which replies the
environment can supply after a given command.

* `Forces` counts complete exchanges. The controller chooses a command at
  the current state and must succeed for every permitted response. A
  command with no possible reply cannot win by default.
* `bisimilar_forces_iff` transfers this guarantee when the observation,
  offers, accepted responses and successor relation are preserved.
* `same_graph` and `different_control` separate reply-labelled behavior
  from control over it.
* `call_bisimilar` relates a single request in the AsyncWait model to the
  actor at the boundary where Iter classifies a reply. A soft wait keeps
  the request open. Interruption recovery closes it.

Wall-clock deadlines, provider liveness and authorization to run a tool
are separate questions. For the distinction between joint transitions
and what one participant can enforce see Alur, Henzinger, Kupferman
and Vardi, [*Alternating Refinement Relations*](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf) (1998).
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.IterController.Choice

open Mettapedia.GSLT.Scope.LabelledBisimulation

section Games

variable {W W' A R O : Type*}

/-- Reach a visible goal within a given number of exchanges. The
controller knows the state and can adapt to each response. -/
def Forces (J : Labelled W A R) (good : W → Prop) : Nat → W → Prop
  | 0, w => good w
  | n+1, w => good w ∨ ∃ a, ∃ ok : J.offers w a,
    (∃ r, J.accepts w a r) ∧ ∀ r yes, Forces J good n (J.next w a ok r yes)

theorem morphism_forces_iff {J : Labelled W A R} {K : Labelled W' A R}
    {see : W → O} {view : W' → O} {f : W → W'}
    (hf : Morphism J see K view f) (goal : O → Prop) (n : Nat) (w : W) :
    Forces J (goal ∘ see) n w ↔ Forces K (goal ∘ view) n (f w) := by
  induction n generalizing w with
  | zero => simp [Forces, hf.observe_eq]
  | succ n ih =>
    rw [Forces, Forces]
    refine or_congr (by simp [hf.observe_eq]) ?_
    have offers (a) := congrFun (hf.offers_eq w) a
    have accepts (a r) := congrFun (congrFun (hf.accepts_eq w) a) r
    constructor
    · rintro ⟨a, ok, ⟨r, yes⟩, safe⟩
      refine ⟨a, (offers a).mpr ok, ⟨r, (accepts a r).mpr yes⟩, fun s ys => ?_⟩
      have h := (ih _).mp (safe s ((accepts a s).mp ys))
      rw [hf.next_eq] at h
      exact h
    · rintro ⟨a, ok, ⟨r, yes⟩, safe⟩
      refine ⟨a, (offers a).mp ok, ⟨r, (accepts a r).mp yes⟩, fun s ys => ?_⟩
      rw [ih, hf.next_eq]
      exact safe s _

/-- Two implementations can be related without identifying their internal
states. The goal can depend on anything the observation exposes. -/
theorem bisimilar_forces_iff {J : Labelled W A R} {K : Labelled W' A R}
    {see : W → O} {view : W' → O} {x : W} {y : W'}
    (h : CrossBisimilar J see K view x y) (goal : O → Prop) (n : Nat) :
    Forces J (goal ∘ see) n x ↔ Forces K (goal ∘ view) n y := by
  obtain ⟨_, _, _, _, _, left, right, eq⟩ := crossBisimilar_iff_cospan.mp h
  rw [morphism_forces_iff left, morphism_forces_iff right, eq]

/-- Forget which command was chosen, retaining the reply and both endpoints. -/
def replyGraph (J : Labelled W A R) (x : W) (r : R) (y : W) : Prop :=
  ∃ a ha hr, J.next x a ha r hr = y

end Games

inductive State where
  | waiting
  | observed (decision : Reaction)
  | closed
  deriving DecidableEq

inductive Mode where
  | replay
  | provider
  deriving DecidableEq

/-- A command names a desired reply. It can select that reply when
replaying. In provider mode it leaves all four alternatives available. -/
def permits : Mode → Reply → Reply → Prop
  | .replay, wanted, actual => wanted = actual
  | .provider, _, _ => True

def request (enabled : State → Prop) (mode : Mode) : Labelled State Reply Reply where
  offers s _ := enabled s
  accepts s a r := enabled s ∧ permits mode a r
  next _ _ _ r _ := .observed (react r)

/-- The graph agrees even at intermediate states, for any common rule
about when to request another reply. -/
theorem same_graph (enabled : State → Prop) :
    replyGraph (request enabled .replay) = replyGraph (request enabled .provider) := by
  funext x r y
  apply propext
  constructor
  · rintro ⟨a, ha, _, rfl⟩
    exact ⟨a, ha, ⟨ha, trivial⟩, rfl⟩
  · rintro ⟨_, ha, _, rfl⟩
    exact ⟨r, ha, ⟨ha, rfl⟩, rfl⟩

/-- For one exchange the difference is exactly existential versus
universal quantification over the delivered reply. -/
theorem one_exchange (mode : Mode) {enabled : State → Prop} {s : State}
    (ready : enabled s) (goal : State → Prop) (miss : ¬ goal s) :
    Forces (request enabled mode) goal 1 s ↔
      match mode with
      | .replay => ∃ r, goal (.observed (react r))
      | .provider => ∀ r, goal (.observed (react r)) := by
  cases mode <;> simp only [Forces, miss, false_or]
  · constructor
    · rintro ⟨a, _, _, next⟩
      exact ⟨a, next a ⟨ready, rfl⟩⟩
    · rintro ⟨r, good⟩
      refine ⟨r, ready, ⟨r, ready, rfl⟩, fun b hb => ?_⟩
      obtain rfl : r = b := hb.2
      exact good
  · constructor
    · rintro ⟨_, _, _, next⟩ r
      exact next r ⟨ready, trivial⟩
    · intro all
      exact ⟨.calls, ready, ⟨.calls, ready, trivial⟩, fun r _ => all r⟩

/-- A retry permits another exchange. Dispatch and recovery leave
this part of the controller. -/
def asking (s : State) : Prop :=
  s = .waiting ∨ s = .observed .shorter ∨ s = .observed .retry

def dispatch (s : State) : Prop := s = .observed .dispatch

theorem dispatch_not_yet {s : State} (ready : asking s) : ¬ dispatch s := by
  rcases ready with rfl | rfl | rfl <;> simp [dispatch]

theorem replay_can_dispatch {s : State} (ready : asking s) :
    Forces (request asking .replay) dispatch 1 s :=
  (one_exchange .replay ready dispatch (dispatch_not_yet ready)).mpr ⟨.calls, rfl⟩

/-- Length-limited replies alone can defeat every finite bound.
The proof never needs a failure, a dead end or a lost message. -/
theorem provider_can_keep_retrying (n : Nat) {s : State} (ready : asking s) :
    ¬ Forces (request asking .provider) dispatch n s := by
  induction n generalizing s with
  | zero => exact dispatch_not_yet ready
  | succ n ih =>
    rintro (now | ⟨_, _, _, next⟩)
    · exact dispatch_not_yet ready now
    · exact ih (s := .observed .shorter) (Or.inr (Or.inl rfl)) (next .length ⟨ready, trivial⟩)

/-- The same offered commands and the same reply graph cannot replace
a bisimulation that respects the command–response pairs. -/
theorem different_control :
    (request asking .replay).offers = (request asking .provider).offers ∧
    replyGraph (request asking .replay) = replyGraph (request asking .provider) ∧
    ¬ CrossBisimilar (request asking .replay) id (request asking .provider) id
        .waiting .waiting := by
  refine ⟨rfl, same_graph _, fun h => ?_⟩
  have ready : asking .waiting := Or.inl rfl
  exact provider_can_keep_retrying 1 ready
    ((bisimilar_forces_iff h dispatch 1).mp (replay_can_dispatch ready))

/-! ## One suspended request

Only deliveries for the captured owner and revision are in this interface.
The three payload numbers below encode test observations. A failed
transport has a distinct terminal. A retry in the larger graph needs a
new request. No step here sends one.
-/

open AsyncWait

def delivery : Reply → Terminal
  | .calls => .answer 0
  | .empty => .answer 1
  | .length => .answer 2
  | .failed => .transportFailure

def status : Option Terminal → State
  | none => .waiting
  | some (.answer 0) => .observed (react .calls)
  | some (.answer 1) => .observed (react .empty)
  | some (.answer 2) => .observed (react .length)
  | some .transportFailure => .observed (react .failed)
  | _ => .closed

def read (owner : Identity) (revision : Nat) (c : Call) : State :=
  if c.id = owner ∧ c.capturedRevision = revision ∧ c.sent = true
    then status c.terminal else .closed

def live (owner : Identity) (revision : Nat) (c : Call) : Prop :=
  c.id = owner ∧ c.capturedRevision = revision ∧ c.sent = true ∧ c.terminal = none

def harness (owner : Identity) (revision : Nat) (mode : Mode) : Labelled Call Reply Reply where
  offers c _ := live owner revision c
  accepts c a r := live owner revision c ∧ permits mode a r
  next c _ _ r _ := settle c owner (delivery r)

theorem status_waiting_iff (t : Option Terminal) : status t = .waiting ↔ t = none := by
  cases t with
  | none => simp [status]
  | some t =>
    cases t with
    | answer n => match n with
      | 0 | 1 | 2 | _+3 => simp [status]
    | _ => simp [status]

theorem read_waiting_iff (owner : Identity) (revision : Nat) (c : Call) :
    read owner revision c = .waiting ↔ live owner revision c := by
  unfold read live
  split <;> simp only [status_waiting_iff, reduceCtorEq] <;> tauto

variable {owner : Identity} {revision : Nat} {c : Call}

theorem read_delivery (h : live owner revision c) (r : Reply) :
    read owner revision (settle c owner (delivery r)) = .observed (react r) := by
  rcases h with ⟨eq, current, sent, empty⟩
  cases r <;> simp [read, settle, eq, current, sent, empty, delivery, status]

/-- Every delivered observation gives the same decision as the Iter
response instruction in the Lean model. It leaves the grants, funds
and history untouched. -/
theorem at_controller (h : live owner revision c) (r : Reply) (layers : Layers) :
    ∃ d, read owner revision (settle c owner (delivery r)) = .observed d ∧
      step (.response r) layers = some (.handle d, layers) :=
  ⟨_, read_delivery h r, rfl⟩

def single (mode : Mode) := request (fun s => s = .waiting) mode

theorem call_morphism (owner : Identity) (revision : Nat) (mode : Mode) :
    Morphism (harness owner revision mode) (read owner revision) (single mode) id
      (read owner revision) where
  observe_eq c := rfl
  offers_eq c := by funext a; exact propext (read_waiting_iff ..)
  accepts_eq c := by funext a r; exact propext (and_congr (read_waiting_iff ..) Iff.rfl)
  next_eq _ _ h r _ := read_delivery h r

theorem call_bisimilar (owner : Identity) (revision : Nat) (mode : Mode) (c : Call) :
    CrossBisimilar (harness owner revision mode) (read owner revision) (single mode) id
      c (read owner revision c) :=
  (call_morphism owner revision mode).crossBisimilar c

/-- Two carriers of the same view preserve all bounded guarantees
for this request, without requiring identical byte counts or wait flags. -/
theorem same_ability {d : Call} (same : read owner revision c = read owner revision d)
    (mode : Mode) (n : Nat) (goal : State → Prop) :
    Forces (harness owner revision mode) (goal ∘ read owner revision) n c ↔
    Forces (harness owner revision mode) (goal ∘ read owner revision) n d := by
  rw [bisimilar_forces_iff (call_bisimilar ..), bisimilar_forces_iff
    (call_bisimilar owner revision mode d), same]

theorem soft_wait_preserves (owner : Identity) (revision : Nat) (mode : Mode)
    (n : Nat) (c : Call) (goal : State → Prop) :
    Forces (harness owner revision mode) (goal ∘ read owner revision) n (softWait c) ↔
    Forces (harness owner revision mode) (goal ∘ read owner revision) n c :=
  same_ability (c := softWait c) (d := c) (owner := owner) (revision := revision) rfl mode n goal

/-- Every reply remains possible from the same pending request. -/
theorem possible_at_wait (h : live owner revision c) (mode : Mode) (r : Reply) :
    ∃ d, replyGraph (harness owner revision mode) (softWait c) r d ∧
      read owner revision d = .observed (react r) := by
  have waiting : live owner revision (softWait c) := h
  have allowed : permits mode r r := by cases mode <;> simp [permits]
  exact ⟨_, ⟨r, waiting, ⟨waiting, allowed⟩, rfl⟩, read_delivery waiting r⟩

/-- Only the replay harness can insist on dispatch. -/
theorem dispatch_at_wait (h : live owner revision c) (mode : Mode) :
    Forces (harness owner revision mode) (dispatch ∘ read owner revision) 1 (softWait c) ↔
      mode = .replay := by
  rw [soft_wait_preserves, bisimilar_forces_iff (call_bisimilar ..),
      (read_waiting_iff ..).mpr h]
  change Forces (single mode) dispatch 1 .waiting ↔ _
  rw [single, one_exchange mode (enabled := fun s => s = .waiting)
    (s := .waiting) rfl dispatch (by simp [dispatch])]
  cases mode with
  | replay => exact iff_of_true ⟨.calls, rfl⟩ rfl
  | provider =>
    refine iff_of_false (fun all => ?_) (by decide)
    exact (show ¬ dispatch (State.observed (react .length)) by simp [dispatch, react]) (all .length)

/-- A local interruption leaves the remote outcome unknown. A later
payload cannot reopen the old terminal. -/
theorem recovery_closes (h : live owner revision c) (r : Reply) :
    read owner revision (recover c) = .closed ∧
    settle (recover c) owner (delivery r) = recover c := by
  rcases h with ⟨eq, current, sent, empty⟩
  have terminal := recovery_records_uncertainty c sent empty
  exact ⟨by simp [read, terminal, status],
    terminal_is_immutable _ _ _ _ terminal⟩

end Mettapedia.Machines.IterController.Choice
