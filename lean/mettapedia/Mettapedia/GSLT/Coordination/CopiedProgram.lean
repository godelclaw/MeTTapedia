module

public import Mettapedia.GSLT.Coordination.UnnoticedRestart
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Basic

/-!
# One program, started twice

A program was stopped, and what it had saved is started twice: in two windows, from a copied folder, from a backup that
comes back while the first is still at work. Suppose nobody can tell a restart (`UnnoticedRestart.Unnoticed`). Then each
of the two goes on as the program would have gone on. Together they don't.

`deeds` is all that a program does while it hears a list of inputs, each deed as often as it is done.

* `start_twice`: one start does what the program would have done, and two starts do all of it twice.
  `copy_unnoticed_iff`: a second copy goes unnoticed only if nothing is left to be done. So to go on unnoticed is one
  thing, and to be the only one that goes on is another.
* **Names make it once.** `named_once`: any number of copies hear the same, each until it stops somewhere, and one of
  them hears all. Who takes every deed once by its name then gets the deeds of one program, whichever copy got through.
  (`Deduplication` is such a receiver.)
* **They don't make it right.** `Small.called_off_with_one`: a promise is called off with one of two copies, and the
  other one keeps it. Its name is the right one, and it is done once. One program would not have done it.
* **One home for every matter.** `divided_by_matter`: where each input concerns one matter, and what is done about it
  depends on nothing else, the copies may divide the matters among them, and together they do what one would have done.
  A lock that lets only one copy run is the case of a single home.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.CopiedProgram

open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.GSLT.UnnoticedRestart

universe u v w m

section General

variable {State : Type u} {Input : Type v} {Deed : Type w} {Saved : Type m}
variable (step : State → Input → State) (act : State → Input → Multiset Deed)

/-- All that the program does while it hears `word`, each deed as often as it is done. -/
def deeds (s : State) : List Input → Multiset Deed
  | [] => 0
  | input :: word => act s input + deeds (step s input) word

@[simp] theorem deeds_nil (s : State) : deeds step act s [] = 0 := rfl

@[simp] theorem deeds_cons (s : State) (input : Input) (word : List Input) :
    deeds step act s (input :: word) = act s input + deeds step act (step s input) word := rfl

theorem deeds_append (s : State) (word later : List Input) :
    deeds step act s (word ++ later) = deeds step act s word + deeds step act (word.foldl step s) later := by
  induction word generalizing s with
  | nil => simp
  | cons input word ih => simp [ih, add_assoc]

variable {step act}

/-- States that no later question tells apart do the same. -/
theorem deeds_congr {s t : State}
    (same : profile (Result := fun _ => Multiset Deed) step (fun input now => act now input) s =
      profile (Result := fun _ => Multiset Deed) step (fun input now => act now input) t)
    (word : List Input) : deeds step act s word = deeds step act t word := by
  induction word generalizing s t with
  | nil => rfl
  | cons input word ih =>
    exact congrArg₂ (· + ·) (congrFun (congrFun same []) input)
      (ih (profile_step step (fun input now => act now input) same input))

/-- One start is not noticed, two starts do everything twice. -/
theorem start_twice {occurs : Set State} {save : State → Saved} {start : Saved → State}
    (unnoticed : Unnoticed (Result := fun _ => Multiset Deed) step (fun input now => act now input) occurs save start)
    {s : State} (hs : s ∈ occurs) (word : List Input) :
    deeds step act (start (save s)) word = deeds step act s word ∧
      deeds step act (start (save s)) word + deeds step act (start (save s)) word = 2 • deeds step act s word := by
  have one := deeds_congr (unnoticed s hs) word
  exact ⟨one, by rw [one, two_nsmul]⟩

/-- A second copy goes unnoticed exactly when there is nothing left to do. -/
theorem copy_unnoticed_iff (s : State) :
    (∀ word, deeds step act s word + deeds step act s word = deeds step act s word) ↔
      ∀ word, deeds step act s word = 0 := by
  simp

/-- Any number of copies, each stopped somewhere, and one that gets through. -/
theorem named_once [DecidableEq Deed] {ι : Type*} (copies : Finset ι) (s : State) (word : List Input)
    (heard : ι → List Input) (each : ∀ i ∈ copies, heard i <+: word) (through : ∃ i ∈ copies, heard i = word) :
    (∑ i ∈ copies, deeds step act s (heard i)).toFinset = (deeds step act s word).toFinset := by
  ext deed
  simp only [Multiset.mem_toFinset, Multiset.mem_sum]
  constructor
  · rintro ⟨i, hi, done⟩
    obtain ⟨rest, eq⟩ := each i hi
    rw [← eq, deeds_append]
    exact Multiset.mem_add.mpr (Or.inl done)
  · intro done
    obtain ⟨i, hi, eq⟩ := through
    exact ⟨i, hi, eq ▸ done⟩

end General

section Divided

variable {Matter : Type u} {Part : Type v} {Message : Type w} {Deed : Type m} [DecidableEq Matter]
variable (stepPart : Part → Message → Part) (actPart : Matter → Part → Message → Multiset Deed)

/-- Every message concerns one matter, and changes the part of the memory that belongs to it. -/
def stepOne (s : Matter → Part) (input : Matter × Message) : Matter → Part :=
  Function.update s input.1 (stepPart (s input.1) input.2)

/-- What is done depends on that part alone. -/
def actOne (s : Matter → Part) (input : Matter × Message) : Multiset Deed :=
  actPart input.1 (s input.1) input.2

variable {stepPart actPart}

/-- What a copy knows of a matter that it hears nothing about makes no difference. -/
theorem deeds_update_of_silent (s : Matter → Part) (matter : Matter) (part : Part) (word : List (Matter × Message))
    (silent : ∀ input ∈ word, input.1 ≠ matter) :
    deeds (stepOne stepPart) (actOne actPart) (Function.update s matter part) word =
      deeds (stepOne stepPart) (actOne actPart) s word := by
  induction word generalizing s with
  | nil => rfl
  | cons input word ih =>
    have other : input.1 ≠ matter := silent input (by simp)
    have rest : ∀ later ∈ word, later.1 ≠ matter := fun later mem => silent later (by simp [mem])
    have moved : stepOne stepPart (Function.update s matter part) input =
        Function.update (stepOne stepPart s input) matter part := by
      simp only [stepOne, Function.update_of_ne other]
      exact Function.update_comm other.symm _ _ _ |>.symm ▸ rfl
    rw [deeds_cons, deeds_cons, moved, ih _ rest]
    simp [actOne, Function.update_of_ne other]

/-- If every matter has one home among the copies, they do together what one would have done. -/
theorem divided_by_matter {ι : Type*} [Fintype ι] [DecidableEq ι] (home : Matter → ι) (s : Matter → Part)
    (word : List (Matter × Message)) :
    ∑ i, deeds (stepOne stepPart) (actOne actPart) s (word.filter fun input => home input.1 = i) =
      deeds (stepOne stepPart) (actOne actPart) s word := by
  induction word generalizing s with
  | nil => simp
  | cons input word ih =>
    rw [deeds_cons, ← ih (stepOne stepPart s input),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (home input.1)),
      ← Finset.add_sum_erase _ (fun i => deeds _ _ (stepOne stepPart s input) _) (Finset.mem_univ (home input.1)),
      ← add_assoc]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      have away : home input.1 ≠ i := (Finset.ne_of_mem_erase hi).symm
      rw [List.filter_cons_of_neg (by simpa using away)]
      refine (deeds_update_of_silent s input.1 _ _ fun later mem same => ?_).symm
      have there := (List.mem_filter.mp mem).2
      rw [same] at there
      exact away (by simpa using there)

end Divided

/-! ## What names can't do -/

namespace Small

/-- What an agent hears that has promised something: the promise is called off, or its time has come. -/
inductive Word
  | calledOff
  | due

/-- Does the promise still stand? -/
def step (_ : Bool) : Word → Bool := fun _ => false

/-- When its time comes it is kept, if it still stands. -/
def act (stands : Bool) : Word → Multiset Unit
  | .calledOff => 0
  | .due => if stands then {()} else 0

/-- One of two copies hears that the promise is called off. By its name the deed is done once. One program would not
have done it. -/
theorem called_off_with_one :
    (deeds step act true [.calledOff, .due] + deeds step act true [.due]).toFinset = {()} ∧
      deeds step act true [.calledOff, .due] = 0 := by
  decide

end Small

end Mettapedia.GSLT.CopiedProgram
