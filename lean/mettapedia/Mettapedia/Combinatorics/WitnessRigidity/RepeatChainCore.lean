import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainPivot

/-!
# Deleting reads while keeping their order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

/-- Exactly one copy of each required letter, in some order. -/
def lists (u : List A) (S : Finset A) :=
  u.Nodup ∧ ∀ j, j ∈ u ↔ j ∈ S

theorem extract {u : List A} {S : Finset A} (h : ∀ j ∈ S, j ∈ u) :
    ∃ v, List.Sublist v u ∧ lists v S := by
  let t := u.filter (fun j => decide (j ∈ S))
  refine ⟨t.dedup,(List.dedup_sublist _).trans List.filter_sublist,
    List.nodup_dedup _,fun j => ?_⟩
  simp only [t,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun e => ⟨h _ e,e⟩⟩

theorem lists.size {u : List A} {S : Finset A} (h : lists u S) : u.length = #S := by
  have e : u.toFinset = S := by ext j; simp [h.2]
  rw [← List.toFinset_card_of_nodup h.1,e]

variable [Fintype A]

def side (i : A) := univ.erase i
def both (i a : A) := (side i).erase a

/-- A pivot with the exceptional letter on one side only. -/
def core (s : List A) :=
  ∃ (a i : A) (u v : List A), s = u ++ i :: v ∧ i ≠ a ∧
    ((lists u (side i) ∧ lists v (both i a)) ∨
     (lists u (both i a) ∧ lists v (side i)))

variable {s : List A}

theorem mem_side {i j : A} : j ∈ side i ↔ j ≠ i := by simp [side]
theorem mem_both {i a j : A} : j ∈ both i a ↔ j ≠ a ∧ j ≠ i := by simp [both,mem_side]

theorem pivot.extract_core (p : pivot s) : ∃ t, List.Sublist t s ∧ core t := by
  obtain ⟨a,i,u,v,rfl,ni,ha,t⟩ := p
  have small (j) (h : j ∈ both i a) : j ∈ u ∧ j ∈ v :=
    t j (mem_both.mp h).1 (mem_both.mp h).2
  rcases List.mem_append.mp ha with l|r
  · have full (j) (h : j ∈ side i) : j ∈ u := by
      by_cases n : j = a
      · exact n.symm ▸ l
      exact (t j n (mem_side.mp h)).1
    obtain ⟨w,sw,pw⟩ := extract full
    obtain ⟨z,sz,pz⟩ := extract (fun j h => (small j h).2)
    exact ⟨_,sw.append (sz.cons_cons i),a,i,w,z,rfl,ni,Or.inl ⟨pw,pz⟩⟩
  have full (j) (h : j ∈ side i) : j ∈ v := by
    by_cases n : j = a
    · exact n.symm ▸ (List.mem_cons.mp r).resolve_left ni.symm
    exact (t j n (mem_side.mp h)).2
  obtain ⟨w,sw,pw⟩ := extract (fun j h => (small j h).1)
  obtain ⟨z,sz,pz⟩ := extract full
  exact ⟨_,sw.append (sz.cons_cons i),a,i,w,z,rfl,ni,Or.inr ⟨pw,pz⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
