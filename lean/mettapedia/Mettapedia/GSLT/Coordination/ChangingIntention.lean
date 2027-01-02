module

public import Mettapedia.GSLT.Coordination.RevisableIntention

/-!
# Keeping an intention while changing one's program

Fix the public contract from `RevisableIntention`. An implementation may change
both its state representation and its rules. Its state can include code, a clock,
or further obligations. For the one promise under test, an internal edit should
behave like an unrelated input. An explicit correction or withdrawal, by the agent or its user, is a public
input. An edit here means a change without such a decision.

`short_iff` characterizes all finite continuations by tests of at most three
events **from every allowed state**. This bounds depth, not the number of states
or inputs to check. It uses separation of the contract's states by two cues.
The implementation supplies a projection and a closed domain. For an infinite
system, experiments at selected states alone cannot certify this condition.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Coordination.ChangingIntention
open RevisableIntention

variable {K S Edit : Type}

structure Machine (K S Edit : Type) where
  live : S → Prop
  view : S → State K
  advance : S → Input K ⊕ Edit → S
  emit : S → Input K ⊕ Edit → Option String
  closed : ∀ s e, live s → live (advance s e)

/-- A program change alone leaves the contract in force. -/
def publicInput : Input K ⊕ Edit → Input K := Sum.elim id fun _ => .unrelated

variable [DecidableEq K] (m : Machine K S Edit)

def Test (s : S) (w : List (Input K ⊕ Edit)) (e : Input K ⊕ Edit) : Prop :=
  m.emit (w.foldl m.advance s) e =
    report (publicInput e) ((w.map publicInput).foldl step (m.view s))

def Faithful : Prop := ∀ s, m.live s → ∀ w e, Test m s w e

def Local : Prop :=
  ∀ s, m.live s → ∀ a,
    m.emit s a = report (publicInput a) (m.view s) ∧
    m.view (m.advance s a) = step (m.view s) (publicInput a)

theorem local_all (ok : Local m) : Faithful m := by
  intro s hs w
  induction w generalizing s with
  | nil => exact fun e => (ok s hs e).1
  | cons a w ih =>
    intro e
    simpa only [Test, List.map_cons, List.foldl_cons, (ok s hs a).2] using
      ih _ (m.closed s a hs) e

/-- After any one step, compare the next output and the output one step later,
both from the successor itself and as part of the old run. -/
theorem short_local [Nonempty K]
    (check : ∀ s, m.live s → ∀ w, List.length w ≤ 2 → ∀ e, Test m s w e) :
    Local m := by
  intro s hs a
  refine ⟨check s hs [] (by simp) a, (two_cues_suffice _ _).mp ?_⟩
  have ha := m.closed s a hs
  constructor
  · intro e
    exact (check _ ha [] (by simp) (.inl e)).symm.trans
      (check s hs [a] (by simp) (.inl e))
  · intro b e
    exact (check _ ha [.inl b] (by simp) (.inl e)).symm.trans
      (check s hs [a, .inl b] (by simp) (.inl e))

theorem short_iff [Nonempty K] :
    Faithful m ↔ ∀ s, m.live s → ∀ w, List.length w ≤ 2 → ∀ e, Test m s w e :=
  ⟨fun ok s hs w _ => ok s hs w, fun check => local_all m (short_local m check)⟩

theorem local_iff [Nonempty K] : Faithful m ↔ Local m :=
  ⟨fun ok => short_local m ((short_iff m).mp ok), local_all m⟩

/-- The state left by a migration may use any new representation. The same
future obligations are necessary and sufficient, provided both interpreters
satisfy the local law. -/
theorem migration_iff [Nonempty K] {T : Type} (n : Machine K T Edit)
    (old : Faithful m) (new : Faithful n) {s : S} {t : T}
    (hs : m.live s) (ht : n.live t) :
    (∀ w e, m.emit (List.foldl m.advance s w) e = n.emit (List.foldl n.advance t w) e) ↔
      m.view s = n.view t := by
  have agree (w : List (Input K ⊕ Edit)) (e : Input K ⊕ Edit) :=
    And.intro (old s hs w e) (new t ht w e)
  constructor
  · intro h
    apply (two_cues_suffice _ _).mp
    constructor
    · intro a
      exact (agree [] (.inl a)).1.symm.trans ((h _ _).trans (agree [] (.inl a)).2)
    · intro a b
      exact (agree [.inl a] (.inl b)).1.symm.trans
        ((h _ _).trans (agree [.inl a] (.inl b)).2)
  · intro same w e
    have h := agree w e
    unfold Test at h
    rw [h.1, h.2, same]

/-- Sharpness. A faulty upgrade silently drops only a completely fresh
registration. At that point every single next output is still correct. -/
def forgetFresh : Machine Unit (State Unit) Unit where
  live _ := True
  view := id
  advance s e := match e, s with
    | .inr _, some p => if p.pending () = none then none else s
    | _, _ => step s (publicInput e)
  emit s e := report (publicInput e) s
  closed _ _ _ := trivial

theorem two_events_miss :
    (∀ s w, List.length w ≤ 1 → ∀ e, Test forgetFresh s w e) ∧ ¬ Faithful forgetFresh := by
  constructor
  · intro s w hw e
    cases w with
    | nil => rfl
    | cons a w =>
      have : w = [] := by simpa using hw
      subst w
      cases a with
      | inl a => rfl
      | inr a =>
        cases s with
        | none => rfl
        | some p =>
          simp only [Test, forgetFresh, List.foldl_cons, List.map_cons, List.map_nil,
            List.foldl_nil, id_eq, publicInput, Sum.elim_inr, step]
          split
          · rename_i h
            cases e with
            | inr => rfl
            | inl b => cases b <;> simp [report, h]
          · rfl
  · intro ok
    have h := ok (fresh 1 "desk") trivial [.inr (), .inl (.cue 1 () true)]
      (.inl (.cue 1 () false))
    contradiction

/-- A faithful program cannot choose what counts as its promise. -/
theorem view_unique [Nonempty K] (m : Machine K S Edit) (v : S → State K)
    (ok : Faithful m) (ok' : Faithful {m with view := v}) {s : S} (hs : m.live s) :
    m.view s = v s :=
  (migration_iff m {m with view := v} ok ok' hs hs).mp fun _ _ => rfl

/-- New code that behaves for `n` events and then falls silent. -/
def later : Machine Unit (State Unit × ℕ) Unit where
  live _ := True
  view := Prod.fst
  advance s e := (step s.1 (publicInput e), s.2 - 1)
  emit s e := if s.2 = 0 then none else report (publicInput e) s.1
  closed _ _ _ := trivial

theorem later_run (s : State Unit) (n : ℕ) (w : List (Input Unit ⊕ Unit)) :
    w.foldl later.advance (s, n) = ((w.map publicInput).foldl step s, n - w.length) := by
  induction w generalizing s n with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldl_cons, List.map_cons, List.length_cons]
    rw [show later.advance (s, n) e = (step s (publicInput e), n - 1) from rfl, ih]
    congr 1; omega

/-- However long one tests the state the agent is in now, it does not suffice. -/
theorem no_length_suffices (n : ℕ) :
    ∃ s : State Unit × ℕ, (∀ w, List.length w < n → ∀ e, Test later s w e) ∧
      ¬ ∀ w e, Test later s w e := by
  refine ⟨(some ⟨1, "desk", fun _ => some true⟩, n), ?_, ?_⟩
  · intro w hw e
    unfold Test
    rw [later_run]
    have : n - w.length ≠ 0 := by omega
    simp [later, this]
  · intro all
    have h := all (List.replicate n (.inr ())) (.inl (.cue 1 () false))
    unfold Test at h
    rw [later_run] at h
    have still : ∀ m, (List.replicate m (Input.unrelated : Input Unit)).foldl step
        (some ⟨1, "desk", fun _ => some true⟩) = some ⟨1, "desk", fun _ => some true⟩ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simpa [List.replicate_succ, step] using ih
    have loud : report (.cue 1 () false : Input Unit) (some ⟨1, "desk", fun _ => some true⟩) =
        some "desk" := by simp [report]
    rw [List.map_replicate, show publicInput (.inr () : Input Unit ⊕ Unit) = .unrelated from rfl,
      still] at h
    have h : later.emit (some ⟨1, "desk", fun _ => some true⟩,
          n - (List.replicate n (Sum.inr () : Input Unit ⊕ Unit)).length) (.inl (.cue 1 () false)) =
        report (.cue 1 () false : Input Unit) ((List.replicate n .unrelated).foldl step
          (some ⟨1, "desk", fun _ => some true⟩)) := h
    rw [still, loud] at h
    simp [later] at h

/-! ## A change of program that works

One implementation replays the input history at every question. The other
maintains just the outstanding intention. The change compiles the history
once and subsequently uses the incremental rule. -/

variable (K) in
def replay : Machine K (List (Input K)) Unit where
  live _ := True
  view w := w.foldl step none
  advance w e := w ++ [publicInput e]
  emit w e := report (publicInput e) (w.foldl step none)
  closed _ _ _ := trivial

variable (K) in
def incremental : Machine K (State K) Unit where
  live _ := True
  view := id
  advance s e := step s (publicInput e)
  emit s e := report (publicInput e) s
  closed _ _ _ := trivial

theorem replay_ok : Faithful (replay K) := by
  apply local_all
  intro s _ a
  exact ⟨rfl, by simp [replay]⟩

theorem incremental_ok : Faithful (incremental K) :=
  local_all _ fun _ _ _ => ⟨rfl, rfl⟩

/-- At every cut in a log, exactly one incremental state gives all the
old program's future answers, including after a change of destination. -/
theorem compile_iff [Nonempty K] (log : List (Input K)) (candidate : State K) :
    (∀ w e, (replay K).emit (List.foldl (replay K).advance log w) e =
      (incremental K).emit (List.foldl (incremental K).advance candidate w) e) ↔
      log.foldl step none = candidate :=
  migration_iff _ _ replay_ok incremental_ok (s := log) (t := candidate) trivial trivial

/-- A programmer cannot replace the original observation by a coarser one.
Forgetting a fresh promise preserves its entire *immediate* interface. -/
theorem same_now_different_later (r : Nat) (t : String) (k : K) :
    (∀ e : Input K, report e (fresh r t) = report e none) ∧
    ¬ (∀ w e, (replay K).emit (List.foldl (replay K).advance [.start r t] w) e =
      (incremental K).emit (List.foldl (incremental K).advance none w) e) := by
  let : Nonempty K := ⟨k⟩
  refine ⟨(one_cue_insufficient r t k).1, fun h => ?_⟩
  have wrong := (compile_iff [.start r t] (none : State K)).mp h
  contradiction

end Mettapedia.GSLT.Coordination.ChangingIntention
