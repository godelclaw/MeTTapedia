module

public import Mettapedia.Machines.IterController

/-!
# Behavioral laws for upstream Iter control

The Upstream fragment of Iter.module has four input forms. The host chooses
the signal, validates transformations and classifies provider replies. It
also reports whether the retained call names include nop and whether the
fast counter reached its limit. This file connects those observations to
the same step function used for the decorated controller.

Pacing counts cycles that reach their finish decision. No bound on a
network wait, retry sequence, failed step, or time to solve a task follows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IterController.Upstream

/-- The four input forms exported by the standalone theory. -/
def core : Instruction → Prop
  | .poll .. | .fold .. | .response .. | .finish .. => True
  | _ => False

/-- The only history change on these decisions is the transformation verdict. -/
def note (s : Layers) : Instruction → Layers
  | .fold ok => {s with history := .edited ok :: s.history}
  | _ => s

/-- Unlike a general erasure theorem this also gives existence. Neither a
missing grant nor an empty purse can suppress a pure controller decision. -/
theorem transparent (i : Instruction) (h : core i) :
    ∃ a, choices i = [a] ∧ ∀ s, step i s = some (a, note s i) := by
  cases i <;> simp_all [core, choices, step, note]

theorem trace (xs : List Instruction) (s : Layers) (h : ∀ i ∈ xs, core i) :
    run xs s = some (xs.foldl note s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨_, _, hi⟩ := transparent i (h i (by simp))
    simpa [run, hi] using ih (note s i) (fun j hj => h j (by simp [hj]))

structure Pace where
  count : Nat
  burst : Bool
  post : Bool
  deriving DecidableEq

/-- A proposed call can be refused before the tool executes. In that case
there is no result receipt, but the name is still in the retained list. -/
structure Call where
  name : String
  result : Option Verdict
  deriving DecidableEq

structure Cycle where
  signal : Signal
  calls : List Call
  deriving DecidableEq

def calledNop (cap : Nat) (calls : List Call) : Bool :=
  (calls.take cap).any (fun c => c.name == "nop")

def used (p : Pace) (v : Cycle) : Nat :=
  if v.signal = .user then 0 else p.count + 1

def full (limit : Nat) (p : Pace) (v : Cycle) : Bool := decide (limit ≤ used p v)

def rest (limit cap : Nat) (p : Pace) (v : Cycle) : Bool :=
  calledNop cap v.calls || full limit p v

def next (limit cap : Nat) (p : Pace) (v : Cycle) : Pace := {
  count := if rest limit cap p v then 0 else used p v
  burst := calledNop cap v.calls
  post := if v.signal = .user then false else p.burst || p.post
}

def prompt (p : Pace) (s : Signal) : Answer := prepare s p.burst p.post

/-- Relate the two boundaries of a cycle to the executable rewrites for
arbitrary intermediate layer states. The host supplies the two finish bits. -/
theorem cycle_steps (limit cap : Nat) (p : Pace) (v : Cycle) (s t : Layers) :
    let q := next limit cap p v
    step (.poll v.signal p.burst p.post) s = some (prompt p v.signal, s) ∧
    (∃ d, prompt p v.signal = .prepare d q.post (decide (v.signal = .user))) ∧
    step (.finish (calledNop cap v.calls) (full limit p v)) t =
      some (.boundary (rest limit cap p v) q.burst (rest limit cap p v), t) ∧
    q.count = (if rest limit cap p v then 0 else used p v) := by
  cases v with
  | mk sig calls =>
    cases sig <;> cases p with
    | mk n burst post => cases burst <;> cases post <;> simp [step, prompt, prepare, next, rest]

theorem notices_preserve_direction (p : Pace) : prompt p .notice = prompt p .quiet := by
  simp [prompt, prepare]

theorem task_has_priority (p : Pace) : prompt p .user = .prepare .direct false true := by
  simp [prompt, prepare]

theorem pause_preserves_focus (limit cap : Nat) (p : Pace) (v : Cycle)
    (focus : p.post = false) (same : p.burst = false)
    (ordinary : calledNop cap v.calls = false) (due : full limit p v = true) :
    rest limit cap p v = true ∧
    prompt (next limit cap p v) .quiet = .prepare .continue false false := by
  simp [rest, due, prompt, next, prepare, focus, same, ordinary]

theorem nop_selects_again (limit cap : Nat) (p : Pace) (v : Cycle)
    (called : calledNop cap v.calls = true) :
    rest limit cap p v = true ∧
    prompt (next limit cap p v) .quiet = .prepare .select true false ∧
    prompt (next limit cap p v) .notice = .prepare .select true false := by
  simp [rest, called, prompt, next, prepare]

/-- On a stretch with no new user input, an autonomous cycle cannot
restore a past task. The only way to leave focus is a retained nop. -/
theorem continue_iff (limit cap : Nat) (p : Pace) (vs : List Cycle)
    (quiet : ∀ v ∈ vs, v.signal ≠ .user) :
    prompt (vs.foldl (next limit cap) p) .quiet = .prepare .continue false false ↔
      prompt p .quiet = .prepare .continue false false ∧
        ∀ v ∈ vs, calledNop cap v.calls = false := by
  induction vs generalizing p with
  | nil => simp
  | cons v vs ih =>
    have hv := quiet v (by simp)
    have one : prompt (next limit cap p v) .quiet = .prepare .continue false false ↔
        prompt p .quiet = .prepare .continue false false ∧ calledNop cap v.calls = false := by
      cases p with
      | mk n b a =>
        cases b <;> cases a <;> cases h : calledNop cap v.calls <;>
          simp [prompt, prepare, next, hv, h]
    rw [List.foldl_cons, ih _ (fun j hj => quiet j (by simp [hj])), one]
    simp [and_assoc]

/-- Exact criterion after the most recent user task, including its own
tool batch. It is independent of every preceding state and pace limit. -/
theorem focus_since_task (limit cap : Nat) (p : Pace) (calls : List Call) (vs : List Cycle)
    (quiet : ∀ v ∈ vs, v.signal ≠ .user) :
    let turns := (⟨.user, calls⟩ : Cycle) :: vs
    prompt (turns.foldl (next limit cap) p) .quiet = .prepare .continue false false ↔
      ∀ v ∈ turns, calledNop cap v.calls = false := by
  dsimp only
  rw [List.foldl_cons, continue_iff _ _ _ _ quiet]
  cases h : calledNop cap calls <;> simp [prompt, prepare, next, h]

/-- At the cap, even a later nop cannot change the decision. -/
theorem ignored_suffix (limit cap : Nat) (p : Pace) (sig : Signal) (xs ys : List Call)
    (enough : cap ≤ xs.length) :
    next limit cap p ⟨sig, xs ++ ys⟩ = next limit cap p ⟨sig, xs⟩ := by
  simp only [next, rest, full, used, calledNop, List.take_append_of_le_length enough]
  rfl

/-- Pacing observes retained names. It cannot distinguish an accepted
call from a refused one with the same name, even in a longer batch. -/
theorem outcome_blind (limit cap : Nat) (p : Pace) (sig : Signal) (xs ys : List Call)
    (names : (xs.take cap).map Call.name = (ys.take cap).map Call.name) :
    next limit cap p ⟨sig, xs⟩ = next limit cap p ⟨sig, ys⟩ := by
  have same := congrArg (fun ns => ns.any fun name => name == "nop") names
  simp only [List.any_map, Function.comp_def] at same
  have agree : calledNop cap xs = calledNop cap ys := same
  simp only [next, rest, full, used, agree]
  rfl

/-- A fast segment is a sequence of completed, non-user cycles that
continued without a pause. A new task deliberately starts a new counter. -/
def fastSegment (limit cap : Nat) : Pace → List Cycle → Prop
  | _, [] => True
  | p, v :: vs => v.signal ≠ .user ∧ rest limit cap p v = false ∧
      fastSegment limit cap (next limit cap p v) vs

/-- With the default limit of 20 the twentieth autonomous cycle must
pause or an earlier cycle has already paused. Notices count as cycles. -/
theorem fast_bound (limit cap : Nat) (p : Pace) (vs : List Cycle)
    (initial : p.count < limit) (fast : fastSegment limit cap p vs) :
    p.count + vs.length < limit := by
  induction vs generalizing p with
  | nil => simpa
  | cons v vs ih =>
    obtain ⟨other, keep, tail⟩ := fast
    have eq : (next limit cap p v).count = p.count + 1 := by simp [next, keep, used, other]
    have room : p.count + 1 < limit := by
      have empty := Bool.or_eq_false_iff.mp keep
      simpa [full, used, other] using empty.2
    have later := ih _ (by simpa [eq] using room) tail
    rw [eq] at later
    simp only [List.length_cons]
    omega

/-- A proposed nop can change the next task even without a tool result.
This is the name test of the pinned loop, including the native adapter. -/
theorem refused_nop (p : Pace) (limit cap : Nat) :
    let rejected : Cycle := ⟨.notice, [⟨"nop", none⟩]⟩
    prompt (next limit (cap+1) p rejected) .quiet = .prepare .select true false :=
  (nop_selects_again limit (cap+1) p ⟨.notice, [⟨"nop", none⟩]⟩ (by simp [calledNop])).2.1

/-- In particular, a fresh burst is insufficient evidence that the tool
was authorized. A different rejected name continues the same task. -/
theorem selection_without_grant :
    let opening : Pace := ⟨0, false, false⟩
    let ask (name : String) : Cycle := ⟨.notice, [⟨name, none⟩]⟩
    step (.issue .tool) { funds := [.tool] } = none ∧
    prompt (next 20 10 opening (ask "nop")) .quiet = .prepare .select true false ∧
    prompt (next 20 10 opening (ask "other")) .quiet = .prepare .continue false false := by
  decide

/-- New user turns can reset the counter indefinitely. They need no nop. -/
theorem repeated_user (limit cap : Nat) (p : Pace) (calls : List Call)
    (ordinary : calledNop cap calls = false) :
    let request : Cycle := ⟨.user, calls⟩
    rest (limit+1) cap p request = false ∧ next (limit+1) cap p request = ⟨0, false, false⟩ := by
  simp [rest, ordinary, full, used, next]

#print axioms transparent
#print axioms trace
#print axioms cycle_steps
#print axioms focus_since_task
#print axioms fast_bound
#print axioms refused_nop
#print axioms outcome_blind
#print axioms selection_without_grant

end Mettapedia.Machines.IterController.Upstream
