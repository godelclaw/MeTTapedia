import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumePaths
import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeBranch

/-!
# Isolating all proper paths with fixed boundary colours
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}

theorem along (obs : Local O) (nd : l.Nodup) (a b : Colour) :
    ∃ f : Family O l.toFinset, f.size = ways l.length a b ∧
      ∀ i, (a::(l.map (f.word i)++[b])).IsChain (· ≠ ·) := by
  induction l generalizing a with
  | nil =>
    rw [List.toFinset_nil]
    refine ⟨base O V (a ≠ b),?_,?_⟩
    · change Fintype.card (Fin (if a ≠ b then 1 else 0)) = _
      rw [Fintype.card_fin]
      simp [ways,counts]
    intro i
    have le : i.val < (if a ≠ b then 1 else 0) := i.isLt
    have ne : a ≠ b := by split at le <;> first | assumption | omega
    simpa
  | cons u l ih =>
    obtain ⟨fresh,good⟩ := List.nodup_cons.mp nd
    have outside : u ∉ l.toFinset := by simpa
    obtain ⟨m,hm⟩ := obs a
    choose next size ok using fun j => ih good (shade a j)
    rw [List.toFinset_cons]
    refine ⟨branch outside hm next,?_,?_⟩
    · rw [branch_size,Fintype.sum_bool,size,size,List.length_cons,ways_step]
    intro z
    obtain ⟨i,j,e,r⟩ := branch_word outside hm next l Subset.rfl z
    rw [List.map_cons,e,r,List.cons_append,List.isChain_cons_cons]
    exact ⟨((shade_range a _).mpr ⟨i,rfl⟩).symm,ok i j⟩

theorem close (obs : Local O) (nd : (u::l).Nodup)
    {A : Type} [Fintype A] {letter mark : A → Colour}
    (pick : ∀ i j, O (mark i) (letter j) ↔ i = j) :
    ∃ f : Family O (u::l).toFinset, f.size = Fintype.card A * (counts l.length).1 ∧
      ∀ i, Closed (Diff (f.word i)) (u::l) := by
  obtain ⟨fresh,good⟩ := List.nodup_cons.mp nd
  have outside : u ∉ l.toFinset := by simpa
  choose next size ok using fun j => along obs good (letter j) (letter j)
  rw [List.toFinset_cons]
  refine ⟨branch outside pick next,?_,?_⟩
  · simp [branch_size,size,ways]
  intro z
  obtain ⟨i,j,e,r⟩ := branch_word outside pick next l Subset.rfl z
  rw [Closed]
  apply (List.isChain_map (R := (· ≠ ·)) _).mp
  rw [List.map_append,List.map_cons,List.map_singleton,e,r,List.cons_append]
  exact ok i j

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
