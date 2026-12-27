import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainModel

/-!
# Testing a chain on the assignments with just one true input

A trace may forget any signals it likes. Only the current letter can
be added. An observer that reads one side is constant on the pulses
from the other side. Auxiliary colours do not enter this relaxation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {o : A → Bool} {s : List A}

def pulse (i : A) (j : A) : Bool := decide (i = j)

theorem pulses (i : A) : positive (pulse i) := ⟨i,by simp [pulse]⟩

def on (p : Signal A) := fun i => p (pulse i) = true

def uniform (o : A → Bool) (R : A → Prop) :=
  ∃ b, ∀ i j, o i ≠ b → o j ≠ b → R i → R j

inductive Trace (o : A → Bool) : List A → (A → Prop) → Prop
  | start (i : A) {R : A → Prop} (first : ∀ j, R j → j = i) : Trace o [i] R
  | next {s : List A} {R T : A → Prop} (i : A) :
      Trace o s R → uniform o R → (∀ j, T j → j = i ∨ R j) → Trace o (s ++ [i]) T

theorem private_uniform {p : Signal A} (h : privateMap o p) : uniform o (on p) := by
  obtain ⟨b,e⟩ := h
  refine ⟨b,?_⟩
  intro i j hi hj t
  have g : p (pulse i) = p (pulse j) := by
    refine e _ _ fun k hk => ?_
    have a : i ≠ k := fun z => hi (z ▸ hk)
    have c : j ≠ k := fun z => hj (z ▸ hk)
    simp [pulse,a,c]
  exact g.symm.trans t

theorem trace {p : Signal A} (h : Build o s p) : Trace o s (on p) := by
  induction h with
  | start i => exact .start i (fun j t => by simpa [on,lit,pulse] using t)
  | @next s p q i b r ih =>
    refine .next i ih (private_uniform (owner b)) ?_
    intro j t
    rcases r.choose _ (pulses j) with e|e
    · exact Or.inr (e.symm.trans t)
    · exact Or.inl (by simpa [pulse] using e.symm.trans t)

theorem seen {R : A → Prop} (h : Trace o s R) : ∀ j, R j → j ∈ s := by
  induction h with
  | start i first =>
    intro j t
    simp [first j t]
  | next i _ _ step ih =>
    intro j t
    rcases step j t with e|g
    · simp [e]
    · exact List.mem_append_left _ (ih _ g)

def detectable (o : A → Bool) (s : List A) :=
  ∃ R, Trace o s R ∧ ∀ i, R i

theorem observes (h : works o s) : detectable o s := by
  obtain ⟨p,b,e⟩ := h
  exact ⟨_,trace b,fun i => e _ (pulses i)⟩

theorem necessary (h : detectable o s) : covers s ∧ s ≠ [] := by
  obtain ⟨R,t,f⟩ := h
  refine ⟨fun i => seen t i (f i),?_⟩
  cases t <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
