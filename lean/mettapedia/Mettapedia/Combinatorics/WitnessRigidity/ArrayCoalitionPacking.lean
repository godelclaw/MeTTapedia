import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionBalanced

/-!
# An integral bound on a union from the packing number of the largest supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


variable {G : J → Finset I}

def Full (G : J → Finset I) (q : ℕ) (T : Finset J) :=
  (∀ j ∈ T, (G j).card = q+1) ∧ (T : Set J).PairwiseDisjoint G

theorem Full.mono (h : Full G q T) (hs : U ⊆ T) : Full G q U :=
  ⟨fun j hj => h.1 j (hs hj),h.2.subset (coe_subset.mpr hs)⟩

theorem Full.size (h : Full G q T) : (T.biUnion G).card = (q+1)*T.card := by
  rw [card_biUnion h.2,sum_congr rfl h.1,sum_const,smul_eq_mul,mul_comm]

theorem Full.grow {j : J} (h : Full G q T) (hn : j ∉ T)
    (hj : (G j).card = q+1) (hd : Disjoint (G j) (T.biUnion G)) :
    Full G q (insert j T) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact hj
    exact h.1 i hh
  rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (by simpa)]
  exact ⟨h.2,(disjoint_biUnion_right ..).mp hd⟩

theorem saving (hg : ∀ j, (G j).card ≤ q+1) (F : Finset J) :
    ∃ T ⊆ F, Full G q T ∧ (F.biUnion G).card ≤ q*F.card + T.card := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Full]⟩
  | @insert j F hj ih =>
    obtain ⟨T,hs,hh,hc⟩ := ih
    rw [biUnion_insert,card_insert_of_notMem hj,Nat.mul_succ]
    have he := card_union_add_card_inter (G j) (F.biUnion G)
    by_cases h : (G j ∪ F.biUnion G).card ≤ q*F.card + q + T.card
    · exact ⟨T,hs.trans (subset_insert ..),hh,h⟩
    have := hg j
    have hj' : j ∉ T := fun h => hj (hs h)
    have hd : Disjoint (G j) (F.biUnion G) := disjoint_iff_inter_eq_empty.mpr
      (card_eq_zero.mp (by omega))
    have ht : Disjoint (G j) (T.biUnion G) := hd.mono_right (biUnion_subset_biUnion_of_subset_left G hs)
    refine ⟨insert j T,insert_subset_insert _ hs,hh.grow hj' (by omega) ht,?_⟩
    rw [card_insert_of_notMem hj']
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
