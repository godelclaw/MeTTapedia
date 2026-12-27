import Mettapedia.Combinatorics.WitnessRigidity.CostDualPaths
import Mathlib.Data.Finset.Max

/-!
# Path minima give separating row potentials
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CostDual
open Finset
open scoped Classical

variable {I : Type*} {E : I → I → Prop} {d : I → I → ℝ}
  {i j t : I} {l : List I} {σ : Equiv.Perm I}

def Simple (E : I → I → Prop) (i : I) (l : List I) :=
  (i::l).Nodup ∧ (i::l).IsChain E

theorem cost_append (u v : List I) :
    cost d i (u ++ j :: v) = cost d i (u ++ [j]) + cost d j v := by
  induction u generalizing i with
  | nil => simp [cost]
  | cons a u ih => simp only [List.cons_append,cost,ih,add_assoc]

theorem split {u v : List I} (x : Simple E j (u ++ i :: v)) :
    (i::j::u).Nodup ∧ ((j::u) ++ [i]).IsChain E ∧ Simple E i v := by
  have nd : ((j::u) ++ i::v).Nodup := x.1
  obtain ⟨hl,hr,no⟩ := List.nodup_append.mp nd
  have ch : ((j::u) ++ i::v).IsChain E := x.2
  have left : ((j::u) ++ [i]).IsChain E := by
    have e : (((j::u) ++ [i]) ++ v).IsChain E := by simpa using ch
    exact (List.isChain_append.mp e).1
  exact ⟨List.Nodup.cons (fun m => no i m i (by simp) rfl) hl,left,
    hr,(List.isChain_append.mp ch).2.1⟩

variable [Fintype I]

theorem prepend (h : Nonnegative E d) (zero : ∀ i, d i i = 0)
    (e : E i j) (x : Simple E j l) :
    ∃ a, Simple E i a ∧ cost d i a ≤ d i j + cost d j l := by
  by_cases m : i ∈ j :: l
  · rcases List.mem_cons.mp m with rfl | m
    · exact ⟨l,x,by rw [zero,zero_add]⟩
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
    obtain ⟨nd,ch,s⟩ := split x
    have ok : ((i::j::u) ++ [i]).IsChain E := List.IsChain.cons_cons e ch
    have le := cycle h zero nd ok
    rw [List.cons_append,cost] at le
    refine ⟨v,s,?_⟩
    rw [cost_append, ← add_assoc]
    exact le_add_of_nonneg_left le
  exact ⟨j::l,⟨List.Nodup.cons m x.1,List.IsChain.cons_cons e x.2⟩,le_rfl⟩

theorem minimum (E : I → I → Prop) (d : I → I → ℝ) (i : I) :
    ∃ l, Simple E i l ∧ ∀ a, Simple E i a → cost d i l ≤ cost d i a := by
  have fin : {l | Simple E i l}.Finite :=
    (List.finite_length_le I (Fintype.card I)).subset fun _ x => x.1.of_cons.length_le_card
  have nil : [] ∈ fin.toFinset := fin.mem_toFinset.mpr (by simp [Simple])
  obtain ⟨l,hl,e⟩ := exists_min_image _ (cost d i) ⟨_,nil⟩
  exact ⟨l,fin.mem_toFinset.mp hl,fun a p => e a (fin.mem_toFinset.mpr p)⟩

theorem potential (h : Nonnegative E d) (zero : ∀ i, d i i = 0) :
    ∃ q : I → ℝ, ∀ i j, E i j → q i ≤ d i j + q j := by
  choose l ok low using minimum E d
  refine ⟨fun i => cost d i (l i),fun i j e => ?_⟩
  obtain ⟨a,p,le⟩ := prepend h zero e (ok j)
  exact (low i a p).trans le

end Mettapedia.Combinatorics.WitnessRigidity.CostDual
