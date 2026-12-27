import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainCut

/-!
# Colouring operations for a fixed read sequence

A read can leave the old wire alone, replace it, or set it to true
under a one-party predicate certified by the literal on positive inputs.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {o : A → Bool} {p q : Signal A} {s : List A} {b : Bool}

theorem skip (h : Build o s p) (i : A) : Build o (s ++ [i]) p := by
  obtain ⟨r,g⟩ := owner h
  exact h.next ⟨⟨r,g⟩,fun x => paint (!(p x)),fun _ => 2,
    ⟨r,fun x y e => by simp only [g x y e]⟩,⟨r,fun _ _ _ => rfl⟩,fun _ _ => left _ _⟩

theorem ignore_all (h : Build o s p) (v : List A) : Build o (s ++ v) p := by
  induction v using List.reverseRecOn with
  | nil => simpa
  | append_singleton v i ih => simpa using skip ih i

theorem any_start (o : A → Bool) (u : List A) (h : u ≠ []) : ∃ f, Build o u f := by
  obtain ⟨i,v,rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨lit i,ignore_all (.start i) v⟩

theorem replace_wire (o : A → Bool) (u : List A) (i : A) :
    Build o (u ++ [i]) (lit i) := by
  by_cases e : u = []
  · subst u
    exact .start i
  obtain ⟨p,h⟩ := any_start o u e
  exact h.next ⟨⟨_,lit_reads o i⟩,fun _ => 2,fun x => paint (!(x i)),
    ⟨o i,fun _ _ _ => rfl⟩,⟨o i,fun x y a => by simp only [a i rfl]⟩,fun _ _ => right _ _⟩

theorem activate (h : Build o s p) (r : reads o b p)
    (i : A) (e : reads o b q) (license : ∀ x, positive x → q x = true → x i = true) :
    ∃ f, Build o (s ++ [i]) f ∧ reads o b f ∧ ∀ x, f x = (p x || q x) := by
  let f := fun x => p x || q x
  let a := fun x => if q x then (2 : Colour) else paint (!(p x))
  let c := fun x => if q x then paint false else 2
  have g : reads o b f := by
    intro x y t
    simp only [f,r _ _ t,e _ _ t]
  have u : reads o b a := by
    intro x y t
    simp only [a,r _ _ t,e _ _ t]
  have v : reads o b c := by
    intro x y t
    simp only [c,e _ _ t]
  refine ⟨f,h.next ⟨⟨b,g⟩,a,c,⟨b,u⟩,⟨b,v⟩,?_⟩,g,fun _ => rfl⟩
  intro x hx
  cases t : q x
  · simpa [f,a,c,t] using left (p x) (x i)
  · simpa [f,a,c,t,license x hx t] using right (p x) true

def holds (o : A → Bool) (b : Bool) (s : List A) (p : Signal A) :=
  ∀ x i, i ∈ s → o i = b → x i = true → p x = true


end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
