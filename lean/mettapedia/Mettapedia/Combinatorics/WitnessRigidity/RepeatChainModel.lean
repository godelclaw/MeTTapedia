import Mettapedia.Combinatorics.WitnessRigidity.DynamicCover

/-!
# A three-colour clause chain may read a literal more than once

A letter is an independently variable Boolean input. A word specifies
the fixed sequence of reads, repetitions included. Each wire and each
of the two auxiliary vertices of a triangle can have its own owner.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

abbrev Colour := Fin 3
abbrev Input (A : Type*) := A → Bool
abbrev Signal (A : Type*) := Input A → Bool

def paint (b : Bool) : Colour := if b then 0 else 1

/-- The triangle on a, b and the output, with one contact to each input. -/
def gate (p q r : Bool) (a b : Colour) :=
  a ≠ b ∧ a ≠ paint r ∧ b ≠ paint r ∧ a ≠ paint p ∧ b ≠ paint q

theorem selection : ∀ p q r a b, gate p q r a b → r = p ∨ r = q := by
  unfold gate paint
  decide +kernel

theorem left : ∀ p q, gate p q p (paint (!p)) 2 := by
  unfold gate paint
  decide +kernel

theorem right : ∀ p q, gate p q q 2 (paint (!q)) := by
  unfold gate paint
  decide +kernel

def positive (x : Input A) := ∃ i, x i = true

def lit (i : A) (x : Input A) := x i

def reads {Y : Type*} (o : A → Bool) (b : Bool) (f : Input A → Y) :=
  ∀ x y, (∀ i, o i = b → x i = y i) → f x = f y

def privateMap {Y : Type*} (o : A → Bool) (f : Input A → Y) := ∃ b, reads o b f

def Step (o : A → Bool) (p : Signal A) (i : A) (q : Signal A) :=
  privateMap o q ∧ ∃ a b : Input A → Colour, privateMap o a ∧ privateMap o b ∧
    ∀ x, positive x → gate (p x) (x i) (q x) (a x) (b x)

inductive Build (o : A → Bool) : List A → Signal A → Prop
  | start (i : A) : Build o [i] (lit i)
  | next {s : List A} {p q : Signal A} {i : A} :
      Build o s p → Step o p i q → Build o (s ++ [i]) q

def works (o : A → Bool) (s : List A) :=
  ∃ q, Build o s q ∧ ∀ x, positive x → q x = true

def universal (s : List A) := ∀ o : A → Bool, works o s

def covers (s : List A) := ∀ i, i ∈ s

variable {o : A → Bool} {p q : Signal A} {s : List A} {i : A}

theorem lit_reads (o : A → Bool) (i : A) : reads o (o i) (lit i) :=
  fun _ _ h => h i rfl

theorem owner (h : Build o s p) : privateMap o p := by
  cases h with
  | start i => exact ⟨_,lit_reads o i⟩
  | next _ step => exact step.1

theorem Step.choose (h : Step o p i q) (x : Input A) (pos : positive x) :
    q x = p x ∨ q x = x i := by
  obtain ⟨_,a,b,_,_,ok⟩ := h
  exact selection _ _ _ _ _ (ok x pos)

theorem origin (h : Build o s p) (x : Input A) (pos : positive x) (t : p x = true) :
    ∃ i ∈ s, x i = true := by
  induction h with
  | start i => exact ⟨i,by simp,t⟩
  | @next s p q i _ step ih =>
    rcases (step.choose x pos) with e|e
    · obtain ⟨j,hj,g⟩ := ih (e.symm.trans t)
      exact ⟨j,List.mem_append_left _ hj,g⟩
    · exact ⟨i,by simp,e.symm.trans t⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
