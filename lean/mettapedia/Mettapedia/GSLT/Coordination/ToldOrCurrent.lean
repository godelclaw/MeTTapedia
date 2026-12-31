module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Told or current

A session works with files that others may write at any moment. It looks at a file, goes on, and acts
on what it saw. Nobody makes it wait, and nobody is kept off a file. The program around it only keeps
the stamp each file had when the session began to look at it, and says once when that stamp has moved.
It passes on what others write to the session in the same way, once and before the next decision.

* `told_or_current`: before each decision, every file the session has seen is as it saw it, or it has
  been told that it changed.
* `lines_le_looks`: about a file it is told at most one line for each look of its own, however often
  others write.
* `stops_le`: it is held up at most as often as it looks at files itself and as others write to it. Each
  time it is told something it did not know.
* `for_good_knows`: what cannot be undone is done only when it knows of every change there is.
* `again_runs`: a call that was held back runs when it is made again, unless something else is new.
* `silent_alone`: when nobody else does anything, the program does nothing either.
* `late_stamp_misses`: a stamp taken when the look is over is not enough.
* `who_wrote`: stamps do not say who wrote. A rule that never reports a session's own change during a
  command misses somebody else's.

What is assumed: a stamp grows with each write, a patch is one moment, and the program knows which files
a call looks at. Of a file that a command reads without naming it, it knows nothing. Between the last
check and what is done after it others may still write.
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
  lines : ℕ := 0           -- how many lines the session was told about it
  looks : ℕ := 0           -- how often it looked

namespace One

/-- Something about this file is new to the session. -/
def News (o : One) : Prop := o.due = true ∨ ∃ m, o.mark = some m ∧ m ≠ o.disk
instance (o : One) : Decidable o.News := by
  unfold News
  cases h : o.mark with
  | none => exact decidable_of_iff (o.due = true) (by simp)
  | some m => exact decidable_of_iff (o.due = true ∨ m ≠ o.disk) (by simp)

def written (o : One) : One := { o with disk := o.disk + 1 }
/-- A look begins: what had changed before is noted, then the stamp is taken. -/
def begun (o : One) : One := { o with due := decide o.News, mark := some o.disk, looks := o.looks + 1 }
def read (o : One) : One := { o with seen := some o.disk, told := false }
/-- A patch by the session: the program knows the stamp it left. -/
def patched (o : One) : One :=
  { o with due := decide o.News, disk := o.disk + 1, seen := some (o.disk + 1), told := false,
           mark := some (o.disk + 1), looks := o.looks + 1 }
/-- Before a decision the session is told what is new, once. -/
def heard (o : One) : One :=
  if o.News then { o with told := true, due := false, lines := o.lines + 1,
                          mark := if o.mark = some o.disk then o.mark else none } else o

/-- What always holds: an old picture is told, noted, or shown by the stamp. -/
def Ok (o : One) : Prop :=
  (∀ m, o.mark = some m → m ≤ o.disk) ∧
  (∀ v, o.seen = some v → v ≤ o.disk ∧ (o.told = true ∨ o.due = true ∨ ∃ m, o.mark = some m ∧ m ≤ v)) ∧
  o.lines + o.due.toNat + o.mark.isSome.toNat ≤ o.looks

theorem Ok.written {o : One} (h : o.Ok) : o.written.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m hm => (h1 m hm).trans (Nat.le_succ _), fun v hv => ⟨(h2 v hv).1.trans (Nat.le_succ _), (h2 v hv).2⟩, h3⟩

theorem Ok.begun {o : One} (h : o.Ok) : o.begun.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m hm => by simp_all [One.begun], fun v hv => ?_, ?_⟩
  · obtain ⟨hle, ht | hd | ⟨m, hm, hmv⟩⟩ := h2 v hv
    · exact ⟨hle, Or.inl ht⟩
    · exact ⟨hle, Or.inr (Or.inl (by simp [One.begun, News, hd]))⟩
    · refine ⟨hle, Or.inr ?_⟩
      by_cases e : m = o.disk
      · exact Or.inr ⟨o.disk, rfl, e ▸ hmv⟩
      · exact Or.inl (by simp [One.begun, News, hm, e])
  · have : (decide o.News).toNat ≤ o.due.toNat + o.mark.isSome.toNat := by
      by_cases n : o.News
      · rcases n with n | ⟨m, hm, -⟩
        · have := Bool.toNat_le (decide o.News); simp [n]; omega
        · have := Bool.toNat_le (decide o.News); simp [hm]; omega
      · simp [n]
    simp only [One.begun, Option.isSome_some, Bool.toNat_true]; omega

theorem Ok.read {o : One} (h : o.Ok) (b : ∃ m, o.mark = some m) : o.read.Ok := by
  obtain ⟨m, hm⟩ := b
  exact ⟨h.1, fun v hv => by
    simp only [One.read, Option.some.injEq] at hv
    exact ⟨hv ▸ le_rfl, Or.inr (Or.inr ⟨m, hm, hv ▸ h.1 m hm⟩)⟩, h.2.2⟩

theorem Ok.patched {o : One} (h : o.Ok) : o.patched.Ok := by
  have := h.begun.2.2
  exact ⟨fun m hm => by simp_all [One.patched], fun v hv => by
    simp only [One.patched, Option.some.injEq] at hv
    exact ⟨hv ▸ le_rfl, Or.inr (Or.inr ⟨_, rfl, hv ▸ le_rfl⟩)⟩, by simpa [One.patched, One.begun] using this⟩

theorem Ok.heard {o : One} (h : o.Ok) : o.heard.Ok := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold One.heard
  split_ifs with n e
  · refine ⟨h1, fun v hv => ⟨(h2 v hv).1, Or.inl rfl⟩, ?_⟩
    have : o.due = true := by
      rcases n with n | ⟨m, hm, hne⟩
      · exact n
      · exact absurd (by simpa [hm] using e) hne
    simp [this] at h3 ⊢; omega
  · refine ⟨by simp, fun v hv => ⟨(h2 v hv).1, Or.inl rfl⟩, ?_⟩
    have : 1 ≤ o.due.toNat + o.mark.isSome.toNat := by
      rcases n with n | ⟨m, hm, -⟩ <;> simp [*]
    simp; omega
  · exact ⟨h1, h2, h3⟩

theorem heard_current {o : One} (h : o.Ok) (v : ℕ) (hv : o.heard.seen = some v) :
    o.heard.told = true ∨ v = o.heard.disk := by
  by_cases n : o.News
  · exact Or.inl (by simp [One.heard, n])
  · simp only [One.heard, n, ite_false] at hv ⊢
    obtain ⟨hle, ht | hd | ⟨m, hm, hmv⟩⟩ := h.2.1 v hv
    · exact Or.inl ht
    · exact absurd (Or.inl hd) n
    · have : m = o.disk := by by_contra e; exact n (Or.inr ⟨m, hm, e⟩)
      exact Or.inr (le_antisymm hle (this ▸ hmv))

theorem not_news_heard (o : One) : ¬ o.heard.News := by
  by_cases n : o.News
  · rw [One.heard, ite_eq_left n]
    by_cases e : o.mark = some o.disk <;> simp [News, e]
  · rwa [One.heard, ite_eq_right n]

theorem quiet_begun {o : One} (h : ¬ o.News) : ¬ o.begun.News := by
  rintro (d | ⟨m, hm, hne⟩)
  · exact h (of_decide_eq_true d)
  · exact hne (Option.some.inj hm).symm

theorem quiet_patched {o : One} (h : ¬ o.News) : ¬ o.patched.News := by
  rintro (d | ⟨m, hm, hne⟩)
  · exact h (of_decide_eq_true d)
  · exact hne (Option.some.inj hm).symm

end One

variable {F : Type*} [DecidableEq F]

/-- All files, the words of others, and how often the session was held up. -/
structure World (F : Type*) where
  file : F → One
  unread : ℕ := 0  -- words the session has not been told yet, that somebody has come among them
  words : ℕ := 0   -- how many there have been
  stops : ℕ := 0

/-- What can happen. The lists are what others write while a look goes on, before and after the
moment in which the command reads. `forGood` is a call that cannot be undone, or the end of the work. -/
inductive Step (F : Type*)
  | other (f : F)
  | word
  | look (f : F) (before after : List F)
  | patch (f : F)
  | decide
  | forGood

def at_ (f : F) (g : One → One) (s : F → One) : F → One := Function.update s f (g (s f))
def writes (l : List F) (s : F → One) : F → One := l.foldl (fun s f => at_ f One.written s) s

/-- Something is new to the session. -/
def World.New (w : World F) : Prop := (∃ f, (w.file f).News) ∨ w.unread ≠ 0
def World.heard (w : World F) : World F := { w with file := fun f => (w.file f).heard, unread := 0 }

open Classical in
noncomputable def step (w : World F) : Step F → World F
  | .other f => { w with file := at_ f One.written w.file }
  | .word => { w with unread := w.unread + 1, words := w.words + 1 }
  | .look f b a => { w with file := writes a (at_ f One.read (writes b (at_ f One.begun w.file))) }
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

theorem writes_all {P : One → Prop} (hP : ∀ o, P o → P o.written) (l : List F) :
    ∀ s : F → One, (∀ x, P (s x)) → ∀ x, P (writes l s x) := by
  induction l with
  | nil => exact fun s hs => hs
  | cons f l ih => exact fun s hs => ih _ (at_all f hs (hP _ (hs f)))

theorem writes_mark (l : List F) : ∀ (s : F → One) (x : F), (writes l s x).mark = (s x).mark := by
  induction l with
  | nil => intro s x; rfl
  | cons f l ih =>
    intro s x
    refine (ih (at_ f One.written s) x).trans ?_
    unfold at_
    by_cases e : x = f
    · subst e; simp [One.written]
    · simp [Function.update_of_ne e]

theorem ok_step {w : World F} (h : ∀ f, (w.file f).Ok) (e : Step F) : ∀ f, ((step w e).file f).Ok := by
  cases e with
  | other f => exact at_all f h (h f).written
  | word => exact h
  | look f b a =>
    refine writes_all (P := One.Ok) (fun _ => One.Ok.written) a _ ?_
    have hb := writes_all (P := One.Ok) (fun _ => One.Ok.written) b _ (at_all f h (h f).begun)
    refine at_all f hb ((hb f).read ⟨(w.file f).disk, ?_⟩)
    rw [writes_mark]; simp [at_, One.begun]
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
  simpa [One.heard, n, hv] using this

/-- A call that was held back runs when it is made again and nothing else has happened. -/
theorem again_runs (w : World F) : step (step w .forGood) .forGood = step w .forGood := by
  by_cases n : w.New
  · have : ¬ World.New { w.heard with stops := w.stops + 1 } := by
      rintro (⟨f, hf⟩ | hu)
      · exact One.not_news_heard _ hf
      · exact hu rfl
    simp [step, n, this]
  · simp [step, n]

theorem writes_lines (l : List F) (s : F → One) (x : F) : (writes l s x).lines = (s x).lines := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    refine (ih _).trans ?_
    unfold at_
    by_cases e : x = f
    · subst e; simp [One.written]
    · simp [Function.update_of_ne e]

theorem at_lines {g : One → One} (hg : ∀ o, (g o).lines = o.lines) (f : F) (s : F → One) (x : F) :
    (at_ f g s x).lines = (s x).lines := by
  unfold at_
  by_cases e : x = f
  · subst e; simp [hg]
  · simp [Function.update_of_ne e]

section Count
variable [Fintype F]
def told (w : World F) : ℕ := ∑ f, (w.file f).lines

theorem heard_lines (o : One) : o.lines ≤ o.heard.lines := by
  unfold One.heard; split_ifs <;> simp

theorem stops_step {w : World F} (h : w.stops + w.unread ≤ told w + w.words) (e : Step F) :
    (step w e).stops + (step w e).unread ≤ told (step w e) + (step w e).words := by
  have same : ∀ {s : F → One}, (∀ x, (s x).lines = (w.file x).lines) → ∑ x, (s x).lines = told w :=
    fun h => sum_congr rfl fun x _ => h x
  have more : told w ≤ told w.heard := sum_le_sum fun x _ => heard_lines _
  cases e with
  | other f => simpa [step, told, same (at_lines (g := One.written) (by simp [One.written]) f w.file)] using h
  | word => simp only [step, told] at h ⊢; omega
  | look f b a =>
    have : ∑ x, ((step w (.look f b a)).file x).lines = told w := same fun x => by
      simp only [step]
      rw [writes_lines, at_lines (by simp [One.read]), writes_lines, at_lines (by simp [One.begun])]
    simp only [told] at h ⊢; rw [this]; exact h
  | patch f => simpa [step, told, same (at_lines (g := One.patched) (by simp [One.patched]) f w.file)] using h
  | decide => simp only [step, World.heard] at more ⊢; omega
  | forGood =>
    unfold step
    split_ifs with n
    · rcases n with ⟨f, hf⟩ | hu
      · have : told w < told w.heard := sum_lt_sum (fun x _ => heard_lines _) ⟨f, mem_univ f, by simp [World.heard, One.heard, hf]⟩
        simp only [told, World.heard] at this h ⊢; omega
      · simp only [told, World.heard] at more h ⊢; omega
    · exact h

/-- The session is held up at most as often as it looks at files itself and others write to it. -/
theorem stops_le (disk : F → ℕ) (l : List (Step F)) :
    (run (fresh disk) l).stops ≤ ∑ f, ((run (fresh disk) l).file f).looks + (run (fresh disk) l).words := by
  have all : ∀ (l : List (Step F)) (w : World F), w.stops + w.unread ≤ told w + w.words →
      (run w l).stops + (run w l).unread ≤ told (run w l) + (run w l).words := by
    intro l
    induction l with
    | nil => exact fun w h => h
    | cons e l ih => exact fun w h => ih _ (stops_step h e)
  have h := all l (fresh disk) (by simp [fresh])
  have : told (run (fresh disk) l) ≤ ∑ f, ((run (fresh disk) l).file f).looks :=
    sum_le_sum fun f _ => lines_le_looks disk l f
  omega
end Count

/-- Nobody but the session does anything. -/
def Alone : Step F → Prop
  | .other _ => False
  | .word => False
  | .look _ b a => b = [] ∧ a = []
  | _ => True

theorem quiet_step {w : World F} (h : ¬ w.New) {e : Step F} (a : Alone e) : ¬ (step w e).New := by
  have h1 : ∀ f, ¬ (w.file f).News := fun f n => h (Or.inl ⟨f, n⟩)
  have h2 : w.unread = 0 := by by_contra n; exact h (Or.inr n)
  have files : ∀ {s : F → One}, (∀ f, ¬ (s f).News) → ¬ World.New { w with file := s } := by
    rintro s hs (⟨f, hf⟩ | hu)
    · exact hs f hf
    · exact hu h2
  cases e with
  | other f => exact a.elim
  | word => exact a.elim
  | look f b c =>
    obtain ⟨rfl, rfl⟩ := a
    have q := at_all (P := fun o => ¬ o.News) f h1 (One.quiet_begun (h1 f))
    exact files (at_all (P := fun o => ¬ o.News) f q (q f))
  | patch f => exact files (at_all (P := fun o => ¬ o.News) f h1 (One.quiet_patched (h1 f)))
  | decide =>
    rintro (⟨f, hf⟩ | hu)
    · exact One.not_news_heard _ hf
    · exact hu rfl
  | forGood => simp [step, h]

/-- When nobody else does anything, telling and holding back change nothing: all that remains of the run
is what the session did itself. -/
theorem silent_alone (disk : F → ℕ) (l : List (Step F)) (a : ∀ e ∈ l, Alone e) :
    step (run (fresh disk) l) .decide = run (fresh disk) l ∧
      step (run (fresh disk) l) .forGood = run (fresh disk) l := by
  have q : ∀ (l : List (Step F)) (w : World F), (∀ e ∈ l, Alone e) → ¬ w.New → ¬ (run w l).New := by
    intro l
    induction l with
    | nil => exact fun w _ h => h
    | cons e l ih =>
      exact fun w a h => ih _ (fun x hx => a x (List.mem_cons_of_mem _ hx)) (quiet_step h (a e (List.mem_cons_self ..)))
  have n := q l (fresh disk) a (by simp [World.New, fresh, One.News])
  have n1 : ∀ f, ¬ ((run (fresh disk) l).file f).News := fun f hf => n (Or.inl ⟨f, hf⟩)
  have n2 : (run (fresh disk) l).unread = 0 := by by_contra hu; exact n (Or.inr hu)
  constructor
  · simp [step, World.heard, One.heard, n1, ← n2]
  · simp [step, n]

/-- The stamp is taken when the look is over: a write between the reading and the end is not noticed. -/
theorem late_stamp_misses :
    let late (o : One) : One := { o with mark := some o.disk }
    let o := (late (One.written (One.read { disk := 0 }))).heard
    o.seen = some 0 ∧ o.disk = 1 ∧ o.told = false := by
  simp [One.heard, One.News, One.written, One.read]

/-- What a rule can go by is the stamp before a command and the one after it. Both are the same whether
the command wrote or somebody else. -/
theorem who_wrote (rule : ℕ → ℕ → Bool) (own foreign : One → One)
    (ho : ∀ o, (own o).disk = o.disk + 1) (hf : ∀ o, (foreign o).disk = o.disk + 1)
    (neverOwn : ∀ o : One, rule o.disk (own o).disk = false) (o : One) : rule o.disk (foreign o).disk = false := by
  rw [hf, ← ho]; exact neverOwn o

end Mettapedia.GSLT.Coordination.ToldOrCurrent
