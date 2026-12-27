import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainExact

/-!
# A split fails precisely when both directions are obstructed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

/-- All occurrences of x precede all occurrences of y. -/
def gap (s : List A) (x y : A) :=
  ∃ u v, s = u ++ v ∧ x ∉ v ∧ y ∉ u

def before (o : A → Bool) (s : List A) (b : Bool) :=
  ∃ u v, s = u ++ v ∧ (∀ i, o i = b → i ∈ u) ∧ (∀ i, o i ≠ b → i ∈ v)

variable {o : A → Bool} {s : List A} {b : Bool} {x y : A}

theorem gap.ne (g : gap s x y) (h : covers s) : x ≠ y := by
  obtain ⟨u,v,rfl,l,r⟩ := g
  rintro rfl
  exact r ((List.mem_append.mp (h x)).resolve_right l)

theorem gap.blocks (g : gap s x y) (hx : o x ≠ b) (hy : o y = b) : ¬before o s b := by
  obtain ⟨u,v,rfl,l,r⟩ := g
  rintro ⟨w,z,e,left,right⟩
  rcases List.append_eq_append_iff.mp e with ⟨t,_,hv⟩ | ⟨t,hu,_⟩
  · exact l (hv.symm ▸ List.mem_append_right t (right x hx))
  · exact r (hu.symm ▸ List.mem_append_left t (left y hy))

theorem earliest (need : ∃ i, o i = b) (h : ∀ i, o i = b → i ∈ s) :
    ∃ (u : List A) (i : A) (v : List A), s = u ++ i :: v ∧
      o i = b ∧ i ∉ u ∧ ∀ j, o j = b → j ∈ u ++ [i] := by
  induction s using List.reverseRecOn with
  | nil =>
    obtain ⟨j,hj⟩ := need
    exact (List.not_mem_nil (h j hj)).elim
  | append_singleton s i ih =>
    by_cases ok : ∀ j, o j = b → j ∈ s
    · obtain ⟨u,k,v,rfl,hk,n,t⟩ := ih ok
      exact ⟨u,k,v ++ [i],by simp,hk,n,t⟩
    push Not at ok
    obtain ⟨j,hj,n⟩ := ok
    have e := List.mem_singleton.mp ((List.mem_append.mp (h j hj)).resolve_left n)
    subst j
    exact ⟨s,i,[],rfl,hj,n,h⟩

theorem before_iff (h : covers s) :
    before o s b ↔ ¬∃ x y, gap s x y ∧ o x ≠ b ∧ o y = b := by
  constructor
  · rintro p ⟨x,y,g,hx,hy⟩
    exact g.blocks hx hy p
  intro hn
  by_cases need : ∃ i, o i = b
  · obtain ⟨u,i,v,rfl,hi,miss,full⟩ := earliest need (s := s) (fun j _ => h j)
    refine ⟨u ++ [i],v,by simp,full,?_⟩
    intro x hx
    by_contra e
    have n : x ≠ i := fun z => hx (z.symm ▸ hi)
    exact hn ⟨x,i,⟨u,i :: v,rfl,by simp [n,e],miss⟩,hx,hi⟩
  exact ⟨[],s,by simp,fun i hi => (need ⟨i,hi⟩).elim,fun i _ => h i⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
