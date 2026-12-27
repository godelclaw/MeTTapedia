import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Real.Basic

/-!
# A simple cycle as an assignment with all other entries fixed
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CostDual
open Finset
open scoped Classical

variable {I : Type*} {E : I → I → Prop} {d : I → I → ℝ}
  {i j t : I} {l : List I} {σ : Equiv.Perm I}

noncomputable def cost (d : I → I → ℝ) : I → List I → ℝ
  | _, [] => 0
  | x, y :: rest => d x y + cost d y rest

def follows (σ : Equiv.Perm I) (i j : I) := σ i = j

theorem read (h : (i :: l).Nodup) :
    ((i :: l) ++ [i]).IsChain (follows (i :: l).formPerm) := by
  apply List.isChain_iff_getElem.mpr
  intro k hk
  simp only [List.length_append,List.length_cons,List.length_nil] at hk
  unfold follows
  rw [List.getElem_append_left (by simp; omega)]
  by_cases e : k+1 < (i::l).length
  · rw [List.getElem_append_left e]
    exact List.formPerm_apply_lt_getElem _ h k e
  have eq : k = l.length := by simp at e; omega
  subst k
  rw [List.getElem_append_right (by omega),List.formPerm_apply_getElem_length]
  simp

theorem trace (h : (i :: l).Nodup)
    (go : ((i :: l) ++ [t]).IsChain (follows σ))
    (ok : ((i :: l) ++ [t]).IsChain E) :
    (∀ a ∈ i :: l, E a (σ a)) ∧
      (∑ a ∈ (i :: l).toFinset, d a (σ a)) = cost d i (l ++ [t]) := by
  induction l generalizing i with
  | nil =>
    simp [follows] at go
    simp at ok
    simp [go,ok,cost]
  | cons j l ih =>
    obtain ⟨step,go⟩ := List.isChain_cons_cons.mp go
    obtain ⟨link,ok⟩ := List.isChain_cons_cons.mp ok
    obtain ⟨a,b⟩ := ih h.of_cons go ok
    have eq : σ i = j := step
    refine ⟨?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with e | m
      · simpa only [e,eq] using link
      exact a _ m
    rw [List.toFinset_cons,sum_insert (by simpa using h.notMem),eq,b]
    rfl

variable [Fintype I]

def Valid (E : I → I → Prop) (σ : Equiv.Perm I) :=
  ∀ i, σ i ≠ i → E i (σ i)

def Nonnegative (E : I → I → Prop) (d : I → I → ℝ) :=
  ∀ σ, Valid E σ → 0 ≤ ∑ i, d i (σ i)

theorem cycle (h : Nonnegative E d) (zero : ∀ i, d i i = 0)
    (simple : (i :: l).Nodup) (ok : ((i :: l) ++ [i]).IsChain E) :
    0 ≤ cost d i (l ++ [i]) := by
  let f := (i :: l).formPerm
  obtain ⟨valid,eq⟩ := trace (d := d) simple (read simple) ok
  have all : Valid E f :=
    fun a ha => valid a (List.mem_of_formPerm_apply_ne ha)
  rw [← eq, sum_subset (subset_univ _)]
  · exact h f all
  intro a _ no
  rw [List.formPerm_apply_of_notMem (by simpa using no),zero]

end Mettapedia.Combinatorics.WitnessRigidity.CostDual
