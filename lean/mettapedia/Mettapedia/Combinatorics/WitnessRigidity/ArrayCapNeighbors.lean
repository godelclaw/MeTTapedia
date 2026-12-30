import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapProject

/-!
# A column below a second column spends more positive incidences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


theorem neighbors (hv : Recognizes V k) (hs : ∀ T ∈ V, i ∈ T → S ⊆ T) :
    Fintype.card I ≤ S.card + (column V i).card*(k-S.card) := by
  have hc : (univ : Finset I) ⊆ S ∪ (column V i).biUnion (fun x => x.val \ S) := by
    intro j _
    by_cases hj : j ∈ S
    · exact mem_union_left _ hj
    obtain ⟨T,ht,hi,hj'⟩ := hv.meets i j
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨⟨T,ht⟩,column_mem.mpr hi,mem_sdiff.mpr ⟨hj',hj⟩⟩)
  rw [← card_univ]
  apply (card_le_card hc).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [card_sdiff_of_subset (hs _ x.property (column_mem.mp hx))]
  exact Nat.sub_le_sub_right (hv.small _ x.property) _

theorem basic (hv : Recognizes V k) (i : I) :
    Fintype.card I ≤ 1 + (column V i).card*(k-1) := by
  simpa using neighbors (S := {i}) (i := i) hv
    (fun _ _ hi => singleton_subset_iff.mpr hi)

theorem doubled (hv : Recognizes V k) (hi : i ∈ sources V) :
    Fintype.card I ≤ 2 + (column V i).card*(k-2) := by
  obtain ⟨j,hj⟩ := mem_sources.mp hi
  have hh (T) (ht : T ∈ V) (hi : i ∈ T) : ({i,j} : Finset I) ⊆ T := by
    exact insert_subset hi (singleton_subset_iff.mpr ((deficit_iff.mp hj).2 T ht hi))
  simpa [hj.1] using neighbors hv hh

theorem extra (hv : Recognizes V k) (hk : 2 ≤ k) (i : I) :
    k*Fintype.card I + (if i ∈ sources V then Fintype.card I else 0)
      ≤ 2*k+k*(k-1)*(column V i).card := by
  have he := basic hv i
  split_ifs with h
  · have hh := doubled hv h
    have hg : Fintype.card I ≤ (column V i).card*k := by
      have := hv.positive i
      linarith [congrArg (fun z => (column V i).card * z)
        (Nat.sub_add_cancel (show 1 ≤ k by omega))]
    have ht : k-1 = k-2+1 := by omega
    rw [ht]
    linarith [Nat.mul_le_mul_left k hh]
  linarith [Nat.mul_le_mul_left k he]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
