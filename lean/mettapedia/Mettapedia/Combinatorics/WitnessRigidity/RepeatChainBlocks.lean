import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainSteps

/-!
# One owner can collect exactly the required true inputs in an interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {o : A → Bool} {s : List A} {b : Bool}

theorem first_read (h : ∃ i ∈ s, o i = b) :
    ∃ (l : List A) (i : A) (r : List A), s = l ++ [i] ++ r ∧ o i = b ∧ ∀ j ∈ l, o j ≠ b := by
  induction s with
  | nil => simp at h
  | cons i s ih =>
    by_cases v : o i = b
    · exact ⟨[],i,s,rfl,v,by simp⟩
    have e : ∃ j ∈ s, o j = b := by
      obtain ⟨j,hj,t⟩ := h
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun g => v (g ▸ t)),t⟩
    obtain ⟨l,j,r,rfl,t,f⟩ := ih e
    refine ⟨i::l,j,r,rfl,t,?_⟩
    simpa [v] using f

theorem gather {p : Signal A} (h : Build o s p) (e : reads o b p)
    (u : List A) (q : A → Signal A)
    (obs : ∀ i, reads o b (q i)) (license : ∀ i x, positive x → q i x = true → x i = true) :
    ∃ f, Build o (s ++ u) f ∧ reads o b f ∧ (∀ x, p x = true → f x = true) ∧
      ∀ x i, i ∈ u → q i x = true → f x = true := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨p,by simpa,e,fun _ t => t,by simp⟩
  | append_singleton u i ih =>
    obtain ⟨g,bg,rg,k,d⟩ := ih
    obtain ⟨f,bf,rf,a⟩ := activate bg rg i (obs i) (license i)
    refine ⟨f,by simpa using bf,rf,fun x t => by simp [a,k x t],?_⟩
    intro x j hj t
    rcases List.mem_append.mp hj with z|z
    · simp [a,d x j z t]
    · obtain rfl := List.mem_singleton.mp z
      simp [a,t]

theorem collect {p : Signal A} (h : Build o s p) (e : reads o b p) (u : List A) :
    ∃ f, Build o (s ++ u) f ∧ reads o b f ∧ (∀ x, p x = true → f x = true) ∧ holds o b u f := by
  let q := fun i : A => fun x : Input A => if o i = b then x i else false
  have g (i : A) : reads o b (q i) := by
    intro x y a
    by_cases l : o i = b
    · simp [q,l,a i l]
    · simp [q,l]
  have lic (i : A) (x : Input A) (_ : positive x) (t : q i x = true) : x i = true := by
    exact (show o i = b ∧ x i = true by simpa [q] using t).2
  obtain ⟨f,c,r,k,v⟩ := gather h e u q g lic
  exact ⟨f,c,r,k,fun x i hi l t => v x i hi (by simp [q,l,t])⟩

theorem opening (h : ∃ i ∈ s, o i = b) : ∃ p, Build o s p ∧ reads o b p ∧ holds o b s p := by
  obtain ⟨l,i,r,rfl,e,a⟩ := first_read h
  have t : reads o b (lit i) := e ▸ lit_reads o i
  obtain ⟨f,c,v,k,g⟩ := collect (replace_wire o l i) t r
  refine ⟨f,c,v,?_⟩
  intro x j hj u z
  rcases List.mem_append.mp hj with m|m
  · rcases List.mem_append.mp m with n|n
    · exact (a j n u).elim
    · obtain rfl := List.mem_singleton.mp n
      exact k x z
  · exact g x j m u z

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
