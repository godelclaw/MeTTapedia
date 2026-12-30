import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapThree

/-!
# Universal columns force two fresh tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem requires_two (hh : Fits V u r) (hd : Deficit V i j)
    (hz : ∀ T ∈ V, j ∈ T) : 2 ≤ r := by
  obtain ⟨B,hs,hb,_,hc⟩ := hh
  obtain ⟨T,ht,hi,_⟩ := difference (V := V) hb i j hd
  obtain ⟨x,hx,hy⟩ := hb.bits hd.1 False False
  have he : x.val ∈ B \ V :=
    mem_sdiff.mpr ⟨x.property,fun h => hy.mp (column_mem.mpr (hz _ h))⟩
  have hn : T ≠ x.val := fun h => hx.mp (column_mem.mpr (h ▸ hi))
  have hl := one_lt_card.mpr ⟨_,ht,_,he,hn⟩
  rw [card_sdiff_of_subset hs] at hl
  exact le_trans hl hc

theorem aug_two [Nonempty I] (hh : Fits (augmented V) u r) : 2 ≤ r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine requires_two hh (aug_deficit V i) ?_
  intro T ht
  obtain ⟨S,_,rfl⟩ := mem_image.mp ht
  exact fresh S

theorem avoid [Fintype I] (hv : Recognizes V 2) (hn : 3 ≤ Fintype.card I) (i : I) :
    ∃ T ∈ V, i ∉ T := by
  obtain ⟨j,hj,_⟩ := third hn i i
  obtain ⟨a,ha,hb⟩ := third hn i j
  obtain ⟨T,ht,ha',hj'⟩ := hv.meets a j
  have he : ({a,j} : Finset I) = T := eq_of_subset_of_card_le
    (insert_subset ha' (singleton_subset_iff.mpr hj')) (by rw [card_pair hb]; exact hv.small _ ht)
  exact ⟨_,ht,by rw [← he]; simp [ha.symm,hj.symm]⟩

theorem forced (hm : 3 ≤ m) (hh : AllFit m 3 r) :
    2 ≤ r ∧ largest m 2 ≤ r*3 := by
  have hn : 3 ≤ largest m 2 :=
    (possible_pairs (by decide : 3 ≤ 3) (by decide : 2 ≤ 2) (by simpa using hm)).le
  obtain ⟨I,_,V,he,hv,hc⟩ := padded (by decide : 2 ≤ 2) (by omega : 2 ≤ largest m 2)
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hf := hh (Option I) (augmented V) (by rw [Fintype.card_option]; omega)
    ((aug_card V).trans hc) (aug_recognizes hv (avoid hv (by omega)))
  exact ⟨aug_two hf,he ▸ aug_bound hf⟩

theorem twice (hh : AllFit 2 3 r) : 2 ≤ r := by
  let V : Finset (Finset Unit) := {∅,{()}}
  have hv : Recognizes V 2 := by
    refine ⟨fun _ _ _ => Subsingleton.elim ..,fun _ _ => ⟨{()},by simp [V]⟩,?_⟩
    intro T _
    exact (card_le_univ T).trans (by simp)
  have hf := hh (Option Unit) (augmented V) (by simp)
    (by rw [aug_card]; simp [V]) (aug_recognizes hv (fun _ => ⟨∅,by simp [V]⟩))
  exact aug_two hf

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
