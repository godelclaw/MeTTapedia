import Mettapedia.Combinatorics.WitnessRigidity.MarkedListsCore

/-!
# Simple paths conduct obstructions to a mark
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {A s t : Finset V} {u v w : V}
variable {f g : V → Colour × Bool} {x y z : V → Colour}

open CycleLists ListObstruction ListBranch
variable {p q r : List V}
open Relation

def Separated (E : V → V → Prop) (A : Finset V) :=
  ∀ u ∈ A, ∀ v, ReflTransGen E u v → (v ∈ A → v = u) ∧ ∀ t, Core E t → v ∉ t

theorem reach (h : Seg E u p v) : ReflTransGen E u v := by
  induction p generalizing u with
  | nil => exact .single (List.isChain_cons_cons.mp h).1
  | cons i l ih =>
    obtain ⟨step,sub⟩ := List.isChain_cons_cons.mp h
    exact .head step (ih sub)

theorem simple (h : ReflTransGen E u v) :
    u = v ∨ ∃ p, Seg E u p v ∧ ((u::p)++[v]).Nodup := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b _ e ih =>
    by_cases eq : u = b
    · exact Or.inl eq
    right
    rcases ih with rfl | ⟨p,hp,np⟩
    · exact ⟨[],by simpa [Seg],by simp [eq]⟩
    by_cases old : b ∈ p
    · obtain ⟨i,j,rfl⟩ := List.append_of_mem old
      refine ⟨i,(cut hp).1,?_⟩
      have nd : (((u::i)++[b])++(j++[a])).Nodup := by simpa using np
      exact (nodup_join.mp nd).1
    by_cases same : a = b
    · subst b
      exact ⟨p,hp,np⟩
    exact ⟨_,grow hp e,nodup_join.mpr ⟨np,by simp,by simp [Ne.symm eq,old,Ne.symm same]⟩⟩

theorem endpoints (sym : Std.Symm E) (path : Seg E u p v)
    (sub : ∀ i ∈ (u::p)++[v], i ∈ s) :
    (∃ i ∈ s, E u i) ∧ ∃ i ∈ s, E v i := by
  have first {u v : V} {p : List V} (h : Seg E u p v)
      (sm : ∀ i ∈ (u::p)++[v], i ∈ s) : ∃ i ∈ s, E u i := by
    cases p with
    | nil => exact ⟨v,sm _ (by simp),(List.isChain_cons_cons.mp h).1⟩
    | cons i _ => exact ⟨i,sm _ (by simp),(List.isChain_cons_cons.mp h).1⟩
  refine ⟨first path sub,first (path.reverse sym) ?_⟩
  intro i hi
  apply sub
  simp at hi ⊢
  tauto

theorem inside (sym : Std.Symm E) (path : Seg E u p v)
    (nd : ((u::p)++[v]).Nodup) (sub : ∀ i ∈ (u::p)++[v], i ∈ s)
    (hw : w ∈ p) : ¬Leaf E s w := by
  induction p generalizing u with
  | nil => simp at hw
  | cons i p ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp path
    have low : ∀ j ∈ (i::p)++[v], j ∈ s :=
      fun j hj => sub j (List.mem_cons_of_mem u hj)
    rcases List.mem_cons.mp hw with rfl | m
    · intro leaf
      obtain ⟨j,hj,e⟩ := (endpoints (s := ((w::p)++[v]).toFinset) sym rest
        (fun _ m => List.mem_toFinset.mpr m)).1
      have mem := List.mem_toFinset.mp hj
      have eq := leaf u (sub _ List.mem_cons_self) (sym.symm _ _ edge) j (low _ mem) e
      exact (List.nodup_cons.mp nd).1 (eq.symm ▸ mem)
    exact ih rest (List.nodup_cons.mp nd).2 low m

end Mettapedia.Combinatorics.WitnessRigidity.MarkedLists
