import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapPadding

/-!
# Adjoining an object present in every old test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


def joinRow (T : Finset I) := insert none (T.image some)
def augmented (V : Finset (Finset I)) := V.image joinRow

@[simp] theorem old : some i ∈ joinRow T ↔ i ∈ T := by simp [joinRow]

@[simp] theorem fresh (T : Finset I) : none ∈ joinRow T := mem_insert_self ..

theorem aug_card (V : Finset (Finset I)) : (augmented V).card = V.card := by
  refine card_image_of_injective _ fun A B he => ?_
  ext i
  rw [← old,he,old]

theorem aug_inj (hv : Recognizes V k) (hm : ∀ i, ∃ T ∈ V, i ∉ T) :
    Function.Injective (column (augmented V)) := by
  intro i j he
  have hh (T) (ht : T ∈ V) : i ∈ joinRow T ↔ j ∈ joinRow T := by
    let x : ↥(augmented V) := ⟨_,mem_image_of_mem joinRow ht⟩
    change i ∈ x.val ↔ j ∈ x.val
    rw [← column_mem,← column_mem,he]
  cases i <;> cases j
  · rfl
  · rename_i j
    obtain ⟨T,ht,hj⟩ := hm j
    exact (hj (old.mp ((hh _ ht).mp (fresh T)))).elim
  · rename_i i
    obtain ⟨T,ht,hi⟩ := hm i
    exact (hi (old.mp ((hh _ ht).mpr (fresh T)))).elim
  rename_i i j
  exact congrArg some (determine hv (fun T ht => by simpa using hh T ht))

theorem aug_recognizes [Nonempty I] (hv : Recognizes V k) (hm : ∀ i, ∃ T ∈ V, i ∉ T) :
    Recognizes (augmented V) (k+1) := by
  refine ⟨aug_inj hv hm,?_,?_⟩
  · intro i j
    obtain ⟨z⟩ := ‹Nonempty I›
    obtain ⟨T,ht,hi,hj⟩ := hv.meets (i.getD z) (j.getD z)
    refine ⟨_,mem_image_of_mem joinRow ht,?_,?_⟩
    · cases i <;> simp_all
    cases j <;> simp_all
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (hv.small _ hs)) _)

theorem aug_deficit (V : Finset (Finset I)) (i : I) :
    Deficit (augmented V) (some i) none := by
  apply deficit_iff.mpr
  refine ⟨by simp,fun T ht _ => ?_⟩
  obtain ⟨S,_,rfl⟩ := mem_image.mp ht
  exact fresh S

theorem aug_bound [Fintype I] (hh : Fits (augmented V) u r) :
    Fintype.card I ≤ r*u := by
  obtain ⟨B,hs,hb,hw,hh⟩ := hh
  have hc := (difference (V := augmented V) hb).obligatory
    (fun T ht => hw T (mem_sdiff.mp ht).1) (S := univ.image some) (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact ⟨_,aug_deficit V j⟩)
  rw [card_sdiff_of_subset hs,card_image_of_injective _ (Option.some_injective I),card_univ] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hh)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
