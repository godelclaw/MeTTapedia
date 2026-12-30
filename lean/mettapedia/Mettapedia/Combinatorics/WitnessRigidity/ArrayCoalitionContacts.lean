import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionCounts

/-!
# From pair counts to private rows for two exceptionally frequent competitors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]

variable {x y : I} {b : Bool}


def joint (V : Finset (Finset I)) (i j : I) := (V.filter fun T => i ∈ T ∧ j ∈ T).card
def joined (V : Finset (Finset I)) (i x y : I) :=
  (V.filter fun T => i ∈ T ∧ (x ∈ T ∨ y ∈ T)).card

omit [Fintype I] in
theorem subtype_size (V : Finset (Finset I)) (p : Finset I → Prop) [DecidablePred p] :
    (univ.filter fun x : ↥V => p x.val).card = (V.filter p).card := by
  let S := univ.filter fun x : ↥V => p x.val
  have he : S.image Subtype.val = V.filter p := by
    ext T
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    intro h
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨⟨T,ht⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

omit [Fintype I] in
theorem weight_joint (V : Finset (Finset I)) (i : I) :
    (column V i).card = joint V i i := by
  rw [joint,← subtype_size]
  apply congrArg Finset.card
  ext x
  rw [column_mem,mem_filter]
  simp

omit [Fintype I] in
theorem contact_joint (V : Finset (Finset I)) (hne : i ≠ j) :
    (contact V i j).card = joint V i j := by
  rw [joint,← subtype_size]
  apply congrArg Finset.card
  ext x
  unfold contact affected
  rw [mem_filter,mem_filter,column_mem]
  simp [rivals,hne]

omit [Fintype I] in
theorem pair_joint (V : Finset (Finset I)) (hx : i ≠ x) (hy : i ≠ y) :
    (({x,y} : Finset I).biUnion (contact V i)).card = joined V i x y := by
  rw [joined,← subtype_size]
  apply congrArg Finset.card
  ext r
  rw [mem_filter,biUnion_insert,singleton_biUnion,mem_union]
  unfold contact affected
  rw [mem_filter,mem_filter,column_mem]
  simp [rivals,hx,hy,and_or_left]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
