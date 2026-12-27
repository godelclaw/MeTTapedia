import Mettapedia.Combinatorics.WitnessRigidity.ListBranchIsolation

/-!
# Every core is a disjoint union of cycles when lists are recoverable
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

theorem at_most_two (i j a b k : V) (ne : i ≠ j) (hi : i = a ∨ i = b)
    (hj : j = a ∨ j = b) (hk : k = a ∨ k = b) : k = i ∨ k = j := by
  rcases hi with rfl | rfl <;> rcases hj with e | e <;> grind

theorem sparse [Fintype V] (full : Exact E univ) (sym : Std.Symm E) (irr : ∀ i, ¬E i i) :
    Sparse E := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro h
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp [Thin]
    obtain ⟨l,nd,long,cycle,sub,_⟩ := piece sym irr ne h (two full)
    have bound := isolated full sym irr h nd long cycle
    have away (v) (hv : v ∈ s) (out : v ∉ l.toFinset) (k) (e : E v k) :
        k ∉ l.toFinset := by
      intro hk
      obtain ⟨a,ha,b,hb,jump⟩ := bound k hk
      rcases jump v hv (sym.symm _ _ e) with rfl | rfl <;> contradiction
    have less : s \ l.toFinset ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      intro rev
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < l.toFinset.card by
        rw [List.toFinset_card_of_nodup nd]; omega)
      exact (mem_sdiff.mp (rev (sub hu))).2 hu
    have rest := ih _ less (by
      intro v hv b
      obtain ⟨mem,out⟩ := mem_sdiff.mp hv
      obtain ⟨u,hu,edge,diff⟩ := h v mem b
      exact ⟨u,mem_sdiff.mpr ⟨hu,away v mem out u edge⟩,edge,diff⟩)
    intro v hv i hi vi j hj vj diff k hk vk
    by_cases inside : v ∈ l.toFinset
    · obtain ⟨a,_,b,_,limit⟩ := bound v inside
      exact at_most_two i j a b k diff (limit i hi vi) (limit j hj vj) (limit k hk vk)
    have keep (i) (hi : i ∈ s) (e : E v i) : i ∈ s \ l.toFinset :=
      mem_sdiff.mpr ⟨hi,away v hv inside i e⟩
    exact rest v (mem_sdiff.mpr ⟨hv,inside⟩) i (keep i hi vi) vi j (keep j hj vj) vj
      diff k (keep k hk vk) vk

theorem exact_iff [Fintype V] (sym : Std.Symm E) (irr : ∀ i, ¬E i i) :
    Exact E univ ↔ Sparse E ∧ Bipartite E :=
  ⟨fun h => ⟨sparse h sym irr,two h⟩,fun h => h.1.exact sym irr h.2 _⟩

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
