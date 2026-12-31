module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Told or current

A session works with files that others may write at any moment. It looks at a file, goes on, and acts
on what it saw. Nobody makes it wait, and nobody is kept off a file. The program around it only keeps
the stamp each file had when the session began to look at it. When that stamp has moved, it says so
once: in the result of a command, if it moved while the command ran, and otherwise before the next
decision. What others write to the session is passed on in the same way.

A decision is one reply of the session, with all the calls in it.

* `told_or_current`: before each decision, every file the session has seen is as it saw it, or it has
  been told that it changed.
* `result_names_all`: a command's result names each file the program follows that was written while the
  command ran, whoever wrote it. Nothing is guessed, and nothing is kept back.
* `lines_le_looks`: apart from the results it is told at most one line about a file for each look of its
  own, however often others write.
* `stops_le`: it is held up at most once for each look, once for each command and once for each word that
  others write to it. Each time there is something it did not know.
* `for_good_knows`: what cannot be undone is done only when it knows of every change there is.
* `again_runs`: a call that was held back runs when it is made again, unless something else is new.
* `silent_alone`: when nobody else does anything and its own commands only read, the program does nothing
  either.
* `late_stamp_misses`: a stamp taken when the look is over is not enough.
* `who_wrote`: stamps do not say who wrote. A rule that never reports a session's own change during a
  command misses somebody else's. That is why a result says what changed, and not by whom.

What is assumed: a stamp grows with each write, the program knows which files a call looks at, and the
session remembers what it was told. A patch compares and writes in one moment: it takes the stamp that it
finds right before it replaces the file, and only a write between these two steps escapes it. A file is
what its name leads to, so pointing a link elsewhere counts as a write. Of a file that a command reads
without naming it, the program knows nothing. Between the last check and what is done after it others may
still write.
-/

@[expose] public section

set_option autoImplicit false
open Finset
namespace Mettapedia.GSLT.Coordination.ToldOrCurrent

/-- One file, and what the session and the program know of it. -/
structure One where
  disk : ℕ                 -- its stamp now
  seen : Option ℕ := none  -- the stamp of what the session saw last
  told : Bool := false     -- whether it has been told since then that the file changed
  mark : Option ℕ := none  -- the stamp the program keeps
  due : Bool := false      -- a change that was found and is not told yet
  said : Bool := false     -- a change that a command's result names, and the session has not read yet
  lines : ℕ := 0           -- how many lines the session was told about it, apart from results
  looks : ℕ := 0           -- how often it looked

namespace One

/-- Its stamp is not the one the program keeps. -/
def Moved (o : One) : Prop := ∃ m, o.mark = some m ∧ m ≠ o.disk
instance (o : One) : Decidable o.Moved := by
  unfold Moved
  cases h : o.mark with
  | none => exact isFalse (by simp)
  | some m => exact decidable_of_iff (m ≠ o.disk) (by simp)
/-- Something about this file is new to the session. -/
def News (o : One) : Prop := o.due = true ∨ o.said = true ∨ o.Moved

def written (o : One) : One := { o with disk := o.disk + 1 }
/-- Outside a command: a stamp that has moved is noted, and the file is not followed until the next look. -/
def compared (o : One) : One := if o.Moved then { o with due := true, mark := none } else o
/-- A look begins: the stamp is taken. -/
def begun (o : One) : One := { o.compared with mark := some o.disk, looks := o.looks + 1 }
def read (o : One) : One := { o with seen := some o.disk, told := false }
/-- A command ends: its result names the file if its stamp has moved, and the stamp is taken anew. -/
def ended (o : One) : One := if o.Moved then { o with said := true, mark := some o.disk } else o
/-- A patch by the session: the program knows the stamp it left. -/
def patched (o : One) : One :=
  { o.compared with disk := o.disk + 1, seen := some (o.disk + 1), told := false,
                    mark := some (o.disk + 1), looks := o.looks + 1 }
/-- Before a decision the session is told what is new, once, and reads the results. -/
def heard (o : One) : One :=
  { o.compared with told := o.told || (o.compared.due || o.said), due := false, said := false,
                    lines := o.lines + o.compared.due.toNat }

/-- What always holds: an old picture is told, noted, named in a result, or shown by the stamp. -/
def Ok (o : One) : Prop :=
  (∀ m, o.mark = some m → m ≤ o.disk) ∧
  (∀ v, o.seen = some v → v ≤ o.disk ∧
    (o.told = true ∨ o.due = true ∨ o.said = true ∨ ∃ m, o.mark = some m ∧ m ≤ v)) ∧
  o.lines + o.due.toNat + o.mark.isSome.toNat ≤ o.looks

theorem not_moved {o : One} (h : ¬ o.Moved) {m : ℕ} (hm : o.mark = some m) : m = o.disk := by
  by_contra e; exact h ⟨m, hm, e⟩

theorem not_moved_compared (o : One) : ¬ o.compared.Moved := by
  unfold compared; split_ifs with n
  · rintro ⟨m, hm, -⟩; simp at hm
  · exact n

theorem compared_fields (o : One) : o.compared.disk = o.disk ∧ o.compared.seen = o.seen ∧
    o.compared.told = o.told ∧ o.compared.said = o.said ∧ o.compared.lines = o.lines ∧ o.compared.looks = o.looks := by
  unfold compared; split_ifs <;> simp

theorem Ok.written {o : One} (h : o.Ok) : o.written.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun m hm => (h1 m hm).trans (Nat.le_succ _), fun v hv => ⟨(h2 v hv).1.trans (Nat.le_succ _), (h2 v hv).2⟩, h3⟩

theorem Ok.compared {o : One} (h : o.Ok) : o.compared.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold One.compared; split_ifs with n
  · obtain ⟨m, hm, -⟩ := n
    refine ⟨by simp, fun v hv => ⟨(h2 v hv).1, Or.inr (Or.inl rfl)⟩, ?_⟩
    simp only [hm, Option.isSome_some, Bool.toNat_true, Option.isSome_none, Bool.toNat_false] at h3 ⊢; omega
  · exact ⟨h1, h2, h3⟩

theorem Ok.begun {o : One} (h : o.Ok) : o.begun.Ok := by
  obtain ⟨-, h2, h3⟩ := h.compared
  obtain ⟨d, s, t, a, l, k⟩ := compared_fields o
  refine ⟨fun m hm => ?_, fun v hv => ?_, ?_⟩
  · simp only [One.begun, Option.some.injEq] at hm ⊢; omega
  · obtain ⟨hle, hv'⟩ := h2 v (by simpa [One.begun] using hv)
    refine ⟨by simpa [One.begun] using hle, ?_⟩
    rcases hv' with ht | hd | hs | ⟨m, hm, hmv⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (Or.inl hs))
    · have e := not_moved (not_moved_compared o) hm
      exact Or.inr (Or.inr (Or.inr ⟨o.disk, rfl, by omega⟩))
  · have := Nat.zero_le (o.compared.mark.isSome.toNat)
    simp only [One.begun, Option.isSome_some, Bool.toNat_true]; omega

theorem Ok.read {o : One} (h : o.Ok) (b : ∃ m, o.mark = some m) : o.read.Ok := by
  obtain ⟨m, hm⟩ := b
  exact ⟨h.1, fun v hv => by
    simp only [One.read, Option.some.injEq] at hv
    exact ⟨hv ▸ le_rfl, Or.inr (Or.inr (Or.inr ⟨m, hm, hv ▸ h.1 m hm⟩))⟩, h.2.2⟩

theorem Ok.ended {o : One} (h : o.Ok) : o.ended.Ok := by
  unfold One.ended; split_ifs with n
  · obtain ⟨m, hm, -⟩ := n
    refine ⟨by simp, fun v hv => ⟨(h.2.1 v hv).1, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
    simpa [hm] using h.2.2
  · exact h

theorem Ok.patched {o : One} (h : o.Ok) : o.patched.Ok := by
  have := h.begun.2.2
  exact ⟨fun m hm => by simp_all [One.patched], fun v hv => by
    simp only [One.patched, Option.some.injEq] at hv
    exact ⟨hv ▸ le_rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl, hv ▸ le_rfl⟩))⟩, by simpa [One.patched, One.begun] using this⟩

theorem Ok.heard {o : One} (h : o.Ok) : o.heard.Ok := by
  obtain ⟨h1, h2, h3⟩ := h.compared
  obtain ⟨d, s, t, a, l, k⟩ := compared_fields o
  refine ⟨h1, fun v hv => ?_, ?_⟩
  · obtain ⟨hle, ht | hd | hs | hm⟩ := h2 v hv
    · exact ⟨hle, Or.inl (by simp [One.heard, ← t, ht])⟩
    · exact ⟨hle, Or.inl (by simp [One.heard, hd])⟩
    · exact ⟨hle, Or.inl (by simp [One.heard, ← a, hs])⟩
    · exact ⟨hle, Or.inr (Or.inr (Or.inr hm))⟩
  · simp only [One.heard, Bool.toNat_false]; omega

theorem not_news_heard (o : One) : ¬ o.heard.News := by
  rintro (d | s | m)
  · simp [One.heard] at d
  · simp [One.heard] at s
  · exact not_moved_compared o m

theorem heard_current {o : One} (h : o.Ok) (v : ℕ) (hv : o.heard.seen = some v) :
    o.heard.told = true ∨ v = o.heard.disk := by
  obtain ⟨hle, ht | hd | hs | ⟨m, hm, hmv⟩⟩ := h.heard.2.1 v hv
  · exact Or.inl ht
  · exact absurd (Or.inl hd) (not_news_heard o)
  · exact absurd (Or.inr (Or.inl hs)) (not_news_heard o)
  · have := not_moved (fun n => not_news_heard o (Or.inr (Or.inr n))) hm
    exact Or.inr (by omega)

theorem heard_of_quiet {o : One} (h : ¬ o.News) : o.heard = o := by
  have hd : o.due = false := by by_contra d; exact h (Or.inl (by simpa using d))
  have hs : o.said = false := by by_contra s; exact h (Or.inr (Or.inl (by simpa using s)))
  have hm : ¬ o.Moved := fun m => h (Or.inr (Or.inr m))
  obtain ⟨d, s, t, m, u, a, l, k⟩ := o
  simp only at hd hs; subst hd hs
  simp [heard, compared, hm]

theorem quiet_begun {o : One} (h : ¬ o.News) : ¬ o.begun.News := by
  have hm : ¬ o.Moved := fun m => h (Or.inr (Or.inr m))
  have e : o.compared = o := by simp [compared, hm]
  rintro (d | s | ⟨m, hm, hne⟩)
  · exact h (Or.inl (by simpa [begun, e] using d))
  · exact h (Or.inr (Or.inl (by simpa [begun, e] using s)))
  · simp only [begun, e, Option.some.injEq] at hm hne; exact hne hm.symm

theorem quiet_patched {o : One} (h : ¬ o.News) : ¬ o.patched.News := by
  have hm : ¬ o.Moved := fun m => h (Or.inr (Or.inr m))
  have e : o.compared = o := by simp [compared, hm]
  rintro (d | s | ⟨m, hm, hne⟩)
  · exact h (Or.inl (by simpa [patched, e] using d))
  · exact h (Or.inr (Or.inl (by simpa [patched, e] using s)))
  · simp only [patched, Option.some.injEq] at hm hne; exact hne hm.symm

theorem quiet_ended {o : One} (h : ¬ o.News) : o.ended = o := by
  have hm : ¬ o.Moved := fun m => h (Or.inr (Or.inr m))
  simp [ended, hm]

end One

variable {F : Type*} [DecidableEq F]

/-- All files, the words of others, and how often the session was held up. -/
structure World (F : Type*) where
  file : F → One
  unread : ℕ := 0    -- words the session has not been told yet, that somebody has come among them
  words : ℕ := 0     -- how many there have been
  commands : ℕ := 0  -- how many commands have ended
  stops : ℕ := 0

/-- What can happen. The lists are what is written while a look goes on, by others or by the command
itself, before and after the moment in which it reads. `forGood` is a call that cannot be undone, or the
end of the work. -/
inductive Step (F : Type*)
  | other (f : F)
  | word
  | command (f : F) (before after : List F)
  | reader (f : F) (before after : List F)  -- a call that can only read
  | patch (f : F)
  | decide
  | forGood

def at_ (f : F) (g : One → One) (s : F → One) : F → One := Function.update s f (g (s f))
def writes (l : List F) (s : F → One) : F → One := l.foldl (fun s f => at_ f One.written s) s
/-- What happens to the files while a look goes on. -/
def looked (f : F) (before after : List F) (s : F → One) : F → One :=
  writes after (at_ f One.read (writes before (at_ f One.begun fun x => (s x).compared)))

/-- Something is new to the session. -/
def World.New (w : World F) : Prop := (∃ f, (w.file f).News) ∨ w.unread ≠ 0
def World.heard (w : World F) : World F := { w with file := fun f => (w.file f).heard, unread := 0 }

open Classical in
noncomputable def step (w : World F) : Step F → World F
  | .other f => { w with file := at_ f One.written w.file }
  | .word => { w with unread := w.unread + 1, words := w.words + 1 }
  | .command f b a => { w with file := fun x => (looked f b a w.file x).ended, commands := w.commands + 1 }
  | .reader f b a => { w with file := looked f b a w.file }
  | .patch f => { w with file := at_ f One.patched w.file }
  | .decide => w.heard
  | .forGood => if w.New then { w.heard with stops := w.stops + 1 } else w

noncomputable def run (w : World F) (l : List (Step F)) : World F := l.foldl step w
/-- Nothing has been looked at yet. -/
def fresh (disk : F → ℕ) : World F := { file := fun f => { disk := disk f } }

theorem at_all {P : One → Prop} {g : One → One} {s : F → One} (f : F) (hs : ∀ x, P (s x)) (hg : P (g (s f))) :
    ∀ x, P (at_ f g s x) := by
  intro x; unfold at_
  by_cases e : x = f
  · subst e; simpa using hg
  · simpa [Function.update_of_ne e] using hs x

theorem at_same {β : Type*} {p : One → β} {g : One → One} (hg : ∀ o, p (g o) = p o) (f : F) (s : F → One) (x : F) :
    p (at_ f g s x) = p (s x) := by
  unfold at_
  by_cases e : x = f
  · subst e; simp [hg]
  · simp [Function.update_of_ne e]

theorem writes_all {P : One → Prop} (hP : ∀ o, P o → P o.written) (l : List F) :
    ∀ s : F → One, (∀ x, P (s x)) → ∀ x, P (writes l s x) := by
  induction l with
  | nil => exact fun s hs => hs
  | cons f l ih => exact fun s hs => ih _ (at_all f hs (hP _ (hs f)))

theorem writes_same {β : Type*} {p : One → β} (hp : ∀ o, p (One.written o) = p o) (l : List F) :
    ∀ (s : F → One) (x : F), p (writes l s x) = p (s x) := by
  induction l with
  | nil => exact fun s x => rfl
  | cons f l ih => exact fun s x => (ih _ x).trans (at_same hp f s x)

/-- Writing moves the stamp. -/
theorem writes_disk (l : List F) : ∀ (s : F → One) (x : F),
    (s x).disk ≤ (writes l s x).disk ∧ (x ∈ l → (s x).disk < (writes l s x).disk) := by
  induction l with
  | nil => intro s x; simp [writes]
  | cons f l ih =>
    intro s x
    obtain ⟨h1, h2⟩ := ih (at_ f One.written s) x
    have e : writes (f :: l) s = writes l (at_ f One.written s) := rfl
    rw [e]
    by_cases c : x = f
    · subst c
      have : (at_ x One.written s x).disk = (s x).disk + 1 := by simp [at_, One.written]
      exact ⟨by omega, fun _ => by omega⟩
    · have : (at_ f One.written s x).disk = (s x).disk := by simp [at_, Function.update_of_ne c]
      refine ⟨by omega, fun hx => ?_⟩
      have := h2 ((List.mem_cons.mp hx).resolve_left c); omega

theorem looked_ok {s : F → One} (h : ∀ x, (s x).Ok) (f : F) (b a : List F) : ∀ x, (looked f b a s x).Ok := by
  refine writes_all (P := One.Ok) (fun _ => One.Ok.written) a _ ?_
  have hb := writes_all (P := One.Ok) (fun _ => One.Ok.written) b _
    (at_all (P := One.Ok) (g := One.begun) f (fun x => (h x).compared) (h f).compared.begun)
  refine at_all f hb ((hb f).read ⟨(s f).compared.disk, ?_⟩)
  rw [writes_same (p := One.mark) (fun _ => rfl)]; simp [at_, One.begun]

theorem ok_step {w : World F} (h : ∀ f, (w.file f).Ok) (e : Step F) : ∀ f, ((step w e).file f).Ok := by
  cases e with
  | other f => exact at_all f h (h f).written
  | word => exact h
  | command f b a => exact fun x => (looked_ok h f b a x).ended
  | reader f b a => exact looked_ok h f b a
  | patch f => exact at_all f h (h f).patched
  | decide => exact fun f => (h f).heard
  | forGood =>
    unfold step
    split_ifs
    · exact fun f => (h f).heard
    · exact h

theorem ok_run (l : List (Step F)) : ∀ w : World F, (∀ f, (w.file f).Ok) → ∀ f, ((run w l).file f).Ok := by
  induction l with
  | nil => exact fun w h => h
  | cons e l ih => exact fun w h => ih _ (ok_step h e)

omit [DecidableEq F] in
theorem ok_fresh (disk : F → ℕ) (f : F) : ((fresh disk).file f).Ok := by simp [fresh, One.Ok]

/-- Before each decision, every file is as the session saw it last, or it has been told. -/
theorem told_or_current (disk : F → ℕ) (l : List (Step F)) (f : F) (v : ℕ)
    (hv : ((run (fresh disk) (l ++ [.decide])).file f).seen = some v) :
    ((run (fresh disk) (l ++ [.decide])).file f).told = true ∨
      v = ((run (fresh disk) (l ++ [.decide])).file f).disk := by
  have e : run (fresh disk) (l ++ [.decide]) = step (run (fresh disk) l) .decide := by simp [run]
  rw [e] at hv ⊢
  exact One.heard_current (ok_run l _ (ok_fresh disk) f) v hv

/-- A command's result names each file the program follows, the one the command looks at among them, that
was written while the command ran, by whomever and before or after it was read. -/
theorem result_names_all {w : World F} (h : ∀ f, (w.file f).Ok) (f x : F) (b a : List F)
    (follows : x = f ∨ (w.file x).compared.mark.isSome) (wrote : x ∈ b ∨ x ∈ a) :
    ((step w (.command f b a)).file x).said = true := by
  set s0 := at_ f One.begun fun x => (w.file x).compared with hs0
  set s1 := at_ f One.read (writes b s0) with hs1
  have hm : (looked f b a w.file x).mark = (s0 x).mark := by
    rw [looked, writes_same (p := One.mark) (fun _ => rfl), at_same (p := One.mark) (g := One.read) (fun _ => rfl),
      writes_same (p := One.mark) (fun _ => rfl)]
  have hd1 : (s1 x).disk = (writes b s0 x).disk := at_same (p := One.disk) (g := One.read) (fun _ => rfl) f _ x
  obtain ⟨b1, b2⟩ := writes_disk b s0 x
  obtain ⟨a1, a2⟩ := writes_disk a s1 x
  have lt : (s0 x).disk < (looked f b a w.file x).disk := by
    change _ < (writes a s1 x).disk
    rcases wrote with hb | ha
    · have := b2 hb; omega
    · have := a2 ha; omega
  have k : ∃ m, (s0 x).mark = some m ∧ m ≤ (s0 x).disk := by
    have ok0 : (s0 x).Ok := at_all (P := One.Ok) f (fun x => (h x).compared) (h f).compared.begun x
    have some0 : (s0 x).mark.isSome := by
      by_cases c : x = f
      · subst c; simp [hs0, at_, One.begun]
      · rw [hs0]; unfold at_; rw [Function.update_of_ne c]; exact follows.resolve_left c
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp some0
    exact ⟨m, hm, ok0.1 m hm⟩
  obtain ⟨m, hm0, hle⟩ := k
  have mv : (looked f b a w.file x).Moved := ⟨m, hm.trans hm0, by omega⟩
  change ((looked f b a w.file x).ended).said = true
  simp [One.ended, mv]

/-- At most one line for each look, whatever others do. -/
theorem lines_le_looks (disk : F → ℕ) (l : List (Step F)) (f : F) :
    ((run (fresh disk) l).file f).lines ≤ ((run (fresh disk) l).file f).looks := by
  have := (ok_run l _ (ok_fresh disk) f).2.2; omega

/-- What cannot be undone is done only when the session knows of every change there is. -/
theorem for_good_knows {w : World F} (h : ∀ f, (w.file f).Ok) (runs : (step w .forGood).stops = w.stops)
    (f : F) (v : ℕ) (hv : (w.file f).seen = some v) : (w.file f).told = true ∨ v = (w.file f).disk := by
  have n : ¬ (w.file f).News := by
    intro n
    have : w.New := Or.inl ⟨f, n⟩
    simp [step, this] at runs
  have := One.heard_current (h f) v
  rw [One.heard_of_quiet n] at this
  exact this hv

/-- A call that was held back runs when it is made again and nothing else has happened. -/
theorem again_runs (w : World F) : step (step w .forGood) .forGood = step w .forGood := by
  by_cases n : w.New
  · have : ¬ World.New { w.heard with stops := w.stops + 1 } := by
      rintro (⟨f, hf⟩ | hu)
      · exact One.not_news_heard _ hf
      · exact hu rfl
    simp [step, n, this]
  · simp [step, n]

theorem looked_same {β : Type*} {p : One → β} (hw : ∀ o, p (One.written o) = p o) (hr : ∀ o, p (One.read o) = p o)
    (hb : ∀ o, p (One.begun o) = p o) (hc : ∀ o, p (One.compared o) = p o) (f : F) (b a : List F) (s : F → One) (x : F) :
    p (looked f b a s x) = p (s x) := by
  rw [looked, writes_same hw, at_same hr, writes_same hw, at_same hb, hc]

section Count
variable [Fintype F]
def told (w : World F) : ℕ := ∑ f, (w.file f).lines

theorem ended_lines (o : One) : o.ended.lines = o.lines := by unfold One.ended; split_ifs <;> rfl

open Classical in
/-- Whether a result names a change that has not been read. -/
noncomputable def open_ (w : World F) : ℕ := if ∃ f, (w.file f).said = true then 1 else 0

omit [DecidableEq F] in
theorem open_le (w : World F) : open_ w ≤ 1 := by unfold open_; split_ifs <;> omega

omit [DecidableEq F] in
theorem open_same {v w : World F} (h : ∀ f, (v.file f).said = (w.file f).said) : open_ v = open_ w := by
  simp only [open_, h]

theorem stops_step {w : World F} (h : w.stops + w.unread + open_ w ≤ told w + w.words + w.commands) (e : Step F) :
    (step w e).stops + (step w e).unread + open_ (step w e) ≤
      told (step w e) + (step w e).words + (step w e).commands := by
  have same : ∀ {s : F → One}, (∀ x, (s x).lines = (w.file x).lines) → ∑ x, (s x).lines = told w :=
    fun h => sum_congr rfl fun x _ => h x
  have cl : ∀ o : One, o.compared.lines = o.lines := fun o => (One.compared_fields o).2.2.2.2.1
  have cs : ∀ o : One, o.compared.said = o.said := fun o => (One.compared_fields o).2.2.2.1
  have hl : ∀ o : One, o.lines ≤ o.heard.lines := fun o => Nat.le_add_right _ _
  have more : told w ≤ told w.heard := sum_le_sum fun x _ => hl _
  have shut : ∀ n, open_ ({ w.heard with stops := n } : World F) = 0 := fun n => by simp [open_, World.heard, One.heard]
  cases e with
  | other f =>
    have e1 : told (step w (.other f)) = told w := same (at_same (p := One.lines) (g := One.written) (fun _ => rfl) f w.file)
    have e2 : open_ (step w (.other f)) = open_ w := open_same (at_same (p := One.said) (g := One.written) (fun _ => rfl) f w.file)
    rw [e1, e2]; exact h
  | word =>
    have e1 : told (step w .word) = told w := rfl
    have e2 : open_ (step w .word) = open_ w := rfl
    rw [e1, e2]; simp only [step]; omega
  | command f b a =>
    have e1 : told (step w (.command f b a)) = told w := same fun x =>
      (ended_lines _).trans (looked_same (p := One.lines) (fun _ => rfl) (fun _ => rfl) cl cl f b a _ x)
    have := open_le (step w (.command f b a))
    rw [e1]; simp only [step] at this ⊢; omega
  | reader f b a =>
    have e1 : told (step w (.reader f b a)) = told w :=
      same fun x => looked_same (p := One.lines) (fun _ => rfl) (fun _ => rfl) cl cl f b a _ x
    have e2 : open_ (step w (.reader f b a)) = open_ w :=
      open_same fun x => looked_same (p := One.said) (fun _ => rfl) (fun _ => rfl) cs cs f b a _ x
    rw [e1, e2]; exact h
  | patch f =>
    have e1 : told (step w (.patch f)) = told w := same (at_same (p := One.lines) (g := One.patched) cl f w.file)
    have e2 : open_ (step w (.patch f)) = open_ w := open_same (at_same (p := One.said) (g := One.patched) cs f w.file)
    rw [e1, e2]; exact h
  | decide =>
    have : open_ (step w .decide) = 0 := shut w.stops
    rw [this]; simp only [step, World.heard] at more ⊢; omega
  | forGood =>
    unfold step
    split_ifs with n
    · rw [shut]
      rcases n with ⟨f, hd | hs | hm⟩ | hu
      · have : told w < told w.heard := sum_lt_sum (fun x _ => hl _) ⟨f, mem_univ f, by
          have : (w.file f).compared.due = true := by unfold One.compared; split_ifs <;> simp [hd]
          simp [World.heard, One.heard, this]⟩
        simp only [told, World.heard] at this h ⊢; omega
      · have : open_ w = 1 := by simp only [open_]; exact ite_eq_left ⟨f, hs⟩
        simp only [told, World.heard] at more h ⊢; omega
      · have : told w < told w.heard := sum_lt_sum (fun x _ => hl _) ⟨f, mem_univ f, by
          have : (w.file f).compared.due = true := by simp [One.compared, hm]
          simp [World.heard, One.heard, this]⟩
        simp only [told, World.heard] at this h ⊢; omega
      · simp only [told, World.heard] at more h ⊢; omega
    · exact h

/-- The session is held up at most once for each look at a file, once for each command, and once for each
word that others write to it. -/
theorem stops_le (disk : F → ℕ) (l : List (Step F)) :
    (run (fresh disk) l).stops ≤
      ∑ f, ((run (fresh disk) l).file f).looks + (run (fresh disk) l).commands + (run (fresh disk) l).words := by
  have all : ∀ (l : List (Step F)) (w : World F), w.stops + w.unread + open_ w ≤ told w + w.words + w.commands →
      (run w l).stops + (run w l).unread + open_ (run w l) ≤ told (run w l) + (run w l).words + (run w l).commands := by
    intro l
    induction l with
    | nil => exact fun w h => h
    | cons e l ih => exact fun w h => ih _ (stops_step h e)
  have h := all l (fresh disk) (by simp [fresh, open_])
  have : told (run (fresh disk) l) ≤ ∑ f, ((run (fresh disk) l).file f).looks :=
    sum_le_sum fun f _ => lines_le_looks disk l f
  omega
end Count

/-- Nobody but the session does anything, and its commands only read. -/
def Alone : Step F → Prop
  | .other _ => False
  | .word => False
  | .command _ b a => b = [] ∧ a = []
  | .reader _ b a => b = [] ∧ a = []
  | _ => True

theorem quiet_step {w : World F} (h : ¬ w.New) {e : Step F} (a : Alone e) : ¬ (step w e).New := by
  have h1 : ∀ f, ¬ (w.file f).News := fun f n => h (Or.inl ⟨f, n⟩)
  have h2 : w.unread = 0 := by by_contra n; exact h (Or.inr n)
  have c1 : (fun x => (w.file x).compared) = w.file := funext fun x => by
    have : ¬ (w.file x).Moved := fun m => h1 x (Or.inr (Or.inr m))
    simp [One.compared, this]
  have q : ∀ f x, ¬ (looked f [] [] w.file x).News := fun f => by
    have q := at_all (P := fun o => ¬ o.News) f h1 (One.quiet_begun (h1 f))
    simp only [looked, writes, List.foldl_nil, c1]
    exact at_all (P := fun o => ¬ o.News) f q (q f)
  have files : ∀ {v : World F}, v.unread = w.unread → (∀ f, ¬ (v.file f).News) → ¬ v.New := by
    rintro v hv hs (⟨f, hf⟩ | hu)
    · exact hs f hf
    · exact hu (hv.trans h2)
  cases e with
  | other f => exact a.elim
  | word => exact a.elim
  | command f b c =>
    obtain ⟨rfl, rfl⟩ := a
    exact files rfl fun x => by
      change ¬ ((looked f [] [] w.file x).ended).News
      rw [One.quiet_ended (q f x)]; exact q f x
  | reader f b c =>
    obtain ⟨rfl, rfl⟩ := a
    exact files rfl (q f)
  | patch f => exact files rfl (at_all (P := fun o => ¬ o.News) f h1 (One.quiet_patched (h1 f)))
  | decide =>
    rintro (⟨f, hf⟩ | hu)
    · exact One.not_news_heard _ hf
    · exact hu rfl
  | forGood => simp [step, h]

/-- When nobody else does anything and the session's commands only read, telling and holding back change
nothing: all that remains of the run is what the session did itself. -/
theorem silent_alone (disk : F → ℕ) (l : List (Step F)) (a : ∀ e ∈ l, Alone e) :
    step (run (fresh disk) l) .decide = run (fresh disk) l ∧
      step (run (fresh disk) l) .forGood = run (fresh disk) l := by
  have q : ∀ (l : List (Step F)) (w : World F), (∀ e ∈ l, Alone e) → ¬ w.New → ¬ (run w l).New := by
    intro l
    induction l with
    | nil => exact fun w _ h => h
    | cons e l ih =>
      exact fun w a h => ih _ (fun x hx => a x (List.mem_cons_of_mem _ hx)) (quiet_step h (a e (List.mem_cons_self ..)))
  have n := q l (fresh disk) a (by simp [World.New, fresh, One.News, One.Moved])
  have n1 : ∀ f, ((run (fresh disk) l).file f).heard = (run (fresh disk) l).file f :=
    fun f => One.heard_of_quiet fun hf => n (Or.inl ⟨f, hf⟩)
  have n2 : (run (fresh disk) l).unread = 0 := by by_contra hu; exact n (Or.inr hu)
  constructor
  · simp [step, World.heard, n1, ← n2]
  · simp [step, n]

/-- The stamp is taken when the look is over: a write between the reading and the end is not noticed. -/
theorem late_stamp_misses :
    let late (o : One) : One := { o with mark := some o.disk }
    let o := (late (One.written (One.read { disk := 0 }))).ended.heard
    o.seen = some 0 ∧ o.disk = 1 ∧ o.told = false := by
  simp [One.heard, One.ended, One.compared, One.Moved, One.written, One.read]

/-- What a rule can go by is the stamp before a command and the one after it. Both are the same whether
the command wrote or somebody else. -/
theorem who_wrote (rule : ℕ → ℕ → Bool) (own foreign : One → One)
    (ho : ∀ o, (own o).disk = o.disk + 1) (hf : ∀ o, (foreign o).disk = o.disk + 1)
    (neverOwn : ∀ o : One, rule o.disk (own o).disk = false) (o : One) : rule o.disk (foreign o).disk = false := by
  rw [hf, ← ho]; exact neverOwn o

end Mettapedia.GSLT.Coordination.ToldOrCurrent
