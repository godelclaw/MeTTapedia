import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphComponent
import Mettapedia.Combinatorics.WitnessRigidity.DistinctGraphLeaf
import Mettapedia.Combinatorics.WitnessRigidity.ForestCutPairs

/-!
# All row distinctions on bipartite pseudoforests

The structural hypothesis is local to each induced subgraph. If every
vertex has at least two neighbours, every vertex has exactly two.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
open Finset DynamicCover Profile MenuForce ForestCut CycleLists
open scoped Classical

variable {V : Type*} {E F : V → V → Prop} {s t : Finset V}
variable {u v w : V} {x y z : V → Colour}
variable {l p q : List V}

def Sparse (E : V → V → Prop) := ∀ s : Finset V, Core E s → Thin E s

def Bipartite (E : V → V → Prop) := ∃ y, Proper E y ∧ ∀ i, y i ≠ 2

theorem piece (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (ne : s.Nonempty)
    (h : Core E s) (bip : Bipartite E) :
    ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ Closed E l ∧
      l.toFinset ⊆ s ∧ l.length % 2 = 0 := by
  let R := fun i j => i ∈ s ∧ j ∈ s ∧ E i j
  have sm : Std.Symm R := ⟨fun _ _ e => ⟨e.2.1,e.1,sym.symm _ _ e.2.2⟩⟩
  have core : Core R s := by
    intro v hv b
    obtain ⟨u,hu,e,diff⟩ := h v hv b
    exact ⟨u,hu,⟨hv,hu,e⟩,diff⟩
  obtain ⟨v,hv⟩ := ne
  obtain ⟨a,b,t,nonempty,nd,path⟩ :=
    core.close sm (fun i e => irr i e.2.2) v [] (by simpa) (by simp) (by simp)
  have closed : Closed R (a::b::t) := path
  have good : Closed E (a::b::t) := closed.map fun _ _ _ _ e => e.2.2
  have long : 3 ≤ (a::b::t).length := by
    have := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons]
    omega
  obtain ⟨y,legal,two⟩ := bip
  refine ⟨_,nd,long,good,?_,(parity legal two a a good).mpr rfl⟩
  intro i hi
  obtain ⟨_,_,_,_,_,e,_⟩ := neighbours nd long closed closed i (List.mem_toFinset.mp hi)
  exact e.1

theorem Sparse.exact (h : Sparse E) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (bip : Bipartite E) (s : Finset V) : Exact E s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact exact_empty E
    by_cases leaf : ∃ v ∈ s, Leaf E s v
    · obtain ⟨v,hv,hv'⟩ := leaf
      have added := (ih _ (erase_ssubset hv)).leaf sym irr (notMem_erase v s)
        (fun i hi ei j hj ej => hv' i (mem_erase.mp hi).2 ei j (mem_erase.mp hj).2 ej)
      rwa [insert_erase hv] at added
    have core : Core E s := by
      intro v hv u
      by_contra! no
      exact leaf ⟨v,hv,fun i hi ei j hj ej => (no i hi ei).trans (no j hj ej).symm⟩
    obtain ⟨l,nd,long,closed,sub,ev⟩ := piece sym irr ne core bip
    have thin := h s core
    have one := thin.component sym nd long closed sub ev
    have less : s \ l.toFinset ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      intro rev
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < l.toFinset.card by
        rw [List.toFinset_card_of_nodup nd]; omega)
      exact (mem_sdiff.mp (rev (sub hu))).2 hu
    have add := one.union sym (ih _ less) (thin.apart sym nd long closed sub)
    rwa [union_sdiff_self_eq_union,Finset.union_eq_right.mpr sub] at add

end Mettapedia.Combinatorics.WitnessRigidity.DistinctGraph
