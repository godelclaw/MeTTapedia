import Mettapedia.Combinatorics.WitnessRigidity.ListBranchReturn

/-!
# Extending a walk until a forced return
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ListBranch
open Finset DynamicCover Profile MenuForce ForestCut CycleLists DistinctGraph ListObstruction
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {p q r t : List V} {u v w : V}
variable {l : List V} {s : Finset V}

theorem Walk.extend (h : Walk E s u t p w) (core : Core E s)
    (fresh : w ∉ u::(t++p)) : ∃ v, Walk E s u t (p++[w]) v := by
  obtain ⟨v,hv,edge,line⟩ := step core h.mem (u::p)
  refine ⟨v,hv,?_,?_,grow h.path edge,line,by simp⟩
  · intro i hi
    rcases List.mem_append.mp hi with old | new
    · exact h.prev i old
    rw [List.mem_singleton.mp new]
    exact h.mem
  have good : ((u::(t++p))++[w]).Nodup := nodup_join.mpr
    ⟨h.clean,by simp,by simpa using fresh⟩
  simpa only [List.cons_append,List.append_assoc] using good

theorem Walk.bound (h : Walk E s u t p w) : p.length ≤ s.card := by
  have sub : p.toFinset ⊆ s := fun i hi => h.prev i (List.mem_toFinset.mp hi)
  have nd := (nodup_join.mp (List.nodup_cons.mp h.clean).2).2.1
  simpa only [List.toFinset_card_of_nodup nd] using card_le_card sub

theorem Walk.impossible [Fintype V] (full : Exact E univ) (sym : Std.Symm E)
    (irr : ∀ i, ¬E i i) (core : Core E s) (cycle : Seg E u t u)
    (len : 2 ≤ t.length) {p : List V} {w : V} (h : Walk E s u t p w) : False := by
  by_cases old : w ∈ u::(t++p)
  · rcases List.mem_cons.mp old with rfl | rest
    · exact h.base full irr cycle len
    rcases List.mem_append.mp rest with hit | hit
    · exact h.chord_return full sym cycle len hit
    exact h.back full irr cycle len hit
  obtain ⟨v,more⟩ := h.extend core old
  exact more.impossible full sym irr core cycle len
termination_by s.card - p.length
decreasing_by
  have le := more.bound
  simp only [List.length_append,List.length_singleton] at le ⊢
  omega

end Mettapedia.Combinatorics.WitnessRigidity.ListBranch
