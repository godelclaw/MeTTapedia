import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapLargest

/-!
# Pairs provide a lower bound and enough rows for exact padding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem third (hn : 3 ≤ Fintype.card I) (i j : I) : ∃ t, t ≠ i ∧ t ≠ j := by
  have hh : ({i,j} : Finset I).card < (univ : Finset I).card := by
    have := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at this
    rw [card_univ]
    omega
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨t,by simpa using ht⟩

theorem pairs (hn : 3 ≤ Fintype.card I) (hk : 2 ≤ k) :
    Recognizes ((univ : Finset I).powersetCard 2) k := by
  let V := (univ : Finset I).powersetCard 2
  have hp (i j : I) (h : i ≠ j) : ({i,j} : Finset I) ∈ V :=
    mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩
  refine ⟨?_,?_,fun T ht => (mem_powersetCard.mp ht).2.le.trans hk⟩
  · intro i j he
    by_contra hn'
    obtain ⟨t,hti,htj⟩ := third hn i j
    have hd := deficit_iff.mp (show Deficit V i j from ⟨hn',he.le⟩)
    have := hd.2 _ (hp i t hti.symm) (by simp)
    simp [Ne.symm hn',htj.symm] at this
  intro i j
  by_cases h : i = j
  · subst j
    obtain ⟨t,hti,_⟩ := third hn i i
    exact ⟨_,hp i t hti.symm,by simp⟩
  exact ⟨_,hp i j h,by simp⟩

omit [Fintype I] in
theorem possible_pairs (hn : 3 ≤ n) (hk : 2 ≤ k) (hm : n.choose 2 ≤ m) :
    Possible m k n := by
  refine ⟨Fin n,inferInstance,_,Fintype.card_fin _,pairs (by simpa) hk,?_⟩
  simpa [card_powersetCard]

theorem room (hk : 2 ≤ k) :
    (Fintype.card I+1).choose 2 ≤
      (univ.filter fun T : Finset I => T.card ≤ k).card := by
  let S := (univ : Finset I).powersetCard 1
  let T := (univ : Finset I).powersetCard 2
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun U hU hU' => ?_
    have := (mem_powersetCard.mp hU).2
    have := (mem_powersetCard.mp hU').2
    omega
  have hh : S ∪ T ⊆ univ.filter fun U : Finset I => U.card ≤ k := by
    intro U hU
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hU with h|h <;> rw [(mem_powersetCard.mp h).2] <;> omega
  apply le_trans _ (card_le_card hh)
  rw [card_union_of_disjoint hd,Nat.choose_succ_succ' _ 1]
  simp [S,T,card_powersetCard]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
