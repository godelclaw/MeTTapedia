import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainBlocks

/-!
# Changing owner once is sufficient

At the first read of the second side after the cut, the new owner
knows whether any of its inputs are true. If all of them are false,
positivity certifies that the incoming wire is already true.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable {o : A → Bool} {s : List A} {b : Bool}

def silent (o : A → Bool) (b : Bool) (x : Input A) :=
  ∀ i, o i = b → x i ≠ true

theorem silence {x y : Input A} (h : ∀ i, o i = b → x i = y i) :
    silent o b x ↔ silent o b y :=
  ⟨fun g i e => by rw [← h i e]; exact g i e,
    fun g i e => by rw [h i e]; exact g i e⟩

theorem handoff {p : Signal A} (h : Build o s p) {i : A} (e : o i = b)
    (ok : ∀ x, positive x → silent o b x → p x = true) :
    ∃ f, Build o (s ++ [i]) f ∧ reads o b f ∧
      ∀ x, silent o b x ∨ x i = true → f x = true := by
  let f := fun x : Input A => if silent o b x then true else x i
  let a := fun x : Input A => if silent o b x then paint false else 2
  let c := fun x : Input A => if silent o b x then 2 else paint (!(x i))
  have g : reads o b f := by
    intro x y t
    simp only [f,silence t,t i e]
  have u : reads o b a := by
    intro x y t
    simp only [a,silence t]
  have v : reads o b c := by
    intro x y t
    simp only [c,silence t,t i e]
  refine ⟨f,h.next ⟨⟨b,g⟩,a,c,⟨b,u⟩,⟨b,v⟩,?_⟩,g,?_⟩
  · intro x hx
    by_cases t : silent o b x
    · simpa [f,a,c,t,ok x hx t] using left true (x i)
    · simpa [f,a,c,t] using right (p x) (x i)
  · rintro x (t|t) <;> simp [f,t]

theorem switch {p : Signal A} (h : Build o s p) (v : List A)
    (early : ∀ x, positive x → silent o b x → p x = true)
    (late : ∀ j, o j = b → j ∈ v) : works o (s ++ v) := by
  by_cases t : ∃ i ∈ v, o i = b
  · obtain ⟨l,i,r,rfl,e,a⟩ := first_read t
    obtain ⟨f,hf,rf,g⟩ := handoff (ignore_all h l) e early
    obtain ⟨q,hq,_,keep,d⟩ := collect hf rf r
    refine ⟨q,by simpa using hq,?_⟩
    intro x _
    by_cases z : silent o b x
    · exact keep x (g x (Or.inl z))
    unfold silent at z
    push Not at z
    obtain ⟨j,hj,hx⟩ := z
    rcases List.mem_append.mp (late j hj) with v|v
    · rcases List.mem_append.mp v with m|m
      · exact (a _ m hj).elim
      · obtain rfl := List.mem_singleton.mp m
        exact keep x (g x (Or.inr hx))
    · exact d x _ v hj hx
  · exact ⟨p,ignore_all h v,fun x hx => early x hx
      (fun j hj _ => t ⟨j,late j hj,hj⟩)⟩

theorem ordered [Nonempty A] (v : cut o s) : works o s := by
  obtain ⟨b,u,t,rfl,l,r⟩ := v
  by_cases e : ∃ i, o i = b
  · obtain ⟨i,hi⟩ := e
    obtain ⟨p,h,_,g⟩ := opening (s := u) ⟨i,l _ hi,hi⟩
    refine switch (b := !b) h t ?_ ?_
    · rintro x ⟨j,tj⟩ q
      by_cases hj : o j = b
      · exact g x _ (l _ hj) hj tj
      · exact (q j (by cases b <;> simp_all) tj).elim
    · exact fun j hj => r _ (by rw [hj]; simp)
  have f : ∀ i, o i = !b := by
    intro i
    have := not_exists.mp e i
    cases b <;> simp_all
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  obtain ⟨p,h,_,g⟩ := opening (s := u ++ t)
    ⟨i,List.mem_append_right _ (r i (not_exists.mp e i)),f i⟩
  exact ⟨p,h,fun x ⟨j,tj⟩ => g x j (List.mem_append_right _ (r j (not_exists.mp e j))) (f j) tj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
