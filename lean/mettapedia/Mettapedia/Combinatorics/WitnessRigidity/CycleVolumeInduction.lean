import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeComponents

/-!
# An induction principle for observables of bipartite pseudoforests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}
variable {B : ℕ}

theorem induction_on (h : Sparse E) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (bip : Bipartite E) (P : Finset V → Prop) (zero : P ∅)
    (step : ∀ s v, v ∉ s → Leaf E s v → P s → P (insert v s))
    (ring : ∀ s, Thin E s → ∀ l : List V, l.Nodup → 3 ≤ l.length → Closed E l →
      l.toFinset ⊆ s → l.length % 2 = 0 → P l.toFinset)
    (mul : ∀ s t, Apart E s t → P s → P t → P (s ∪ t)) (s : Finset V) : P s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact zero
    by_cases leaf : ∃ v ∈ s, Leaf E s v
    · obtain ⟨v,hv,hv'⟩ := leaf
      have added := step _ _ (notMem_erase v s)
        (fun i hi ei j hj ej => hv' i (mem_erase.mp hi).2 ei j (mem_erase.mp hj).2 ej)
        (ih _ (erase_ssubset hv))
      rwa [insert_erase hv] at added
    have core : Core E s := by
      intro v hv u
      by_contra! no
      exact leaf ⟨v,hv,fun i hi ei j hj ej => (no i hi ei).trans (no j hj ej).symm⟩
    obtain ⟨l,nd,long,closed,sub,ev⟩ := piece sym irr ne core bip
    have thin := h s core
    have one := ring s thin l nd long closed sub ev
    have less : s \ l.toFinset ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      intro rev
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < l.toFinset.card by
        rw [List.toFinset_card_of_nodup nd]; omega)
      exact (mem_sdiff.mp (rev (sub hu))).2 hu
    have add := mul _ _ (thin.apart sym nd long closed sub) one (ih _ less)
    rwa [union_sdiff_self_eq_union,Finset.union_eq_right.mpr sub] at add

theorem provide (model : Scheme O B) (h : Sparse E) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (bip : Bipartite E) (s : Finset V) : Supply O B E s :=
  induction_on h sym irr bip _ (start O B E)
    (fun _ _ fresh small f => f.leaf model sym irr fresh small)
    (fun _ thin _ => cycle model thin sym)
    (fun _ _ apart f g => f.union g sym apart) s

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
