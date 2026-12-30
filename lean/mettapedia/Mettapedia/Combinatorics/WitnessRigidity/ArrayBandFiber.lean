import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandAtom

/-!
# Conditioning on all coordinates outside one side of a pair
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


def count (X S : Finset I) := (X ∩ S).card

theorem decompose (X U : Finset I) : (X \ U) ∪ (X ∩ U) = X := by
  ext i
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

theorem sides {X Y : Finset I} (hs : U ⊆ S) (ht : Disjoint U T) (he : X \ U = Y) :
    count X S = count Y S + (X ∩ U).card ∧ count X T = count Y T := by
  have hh : X ∩ S = (Y ∩ S) ∪ (X ∩ U) := by
    rw [← he]
    ext i
    simp only [mem_sdiff,mem_inter,mem_union]
    have : i ∈ U → i ∈ S := @hs i
    tauto
  have hd : Disjoint (Y ∩ S) (X ∩ U) := by
    rw [← he]
    exact disjoint_left.mpr fun _ hi hj =>
      (mem_sdiff.mp (mem_inter.mp hi).1).2 (mem_inter.mp hj).2
  have he' : X ∩ T = Y ∩ T := by
    rw [← he]
    ext i
    simp only [mem_sdiff,mem_inter]
    have : i ∈ U → i ∉ T := @disjoint_left.mp ht i
    tauto
  unfold count
  rw [hh,card_union_of_disjoint hd,he']
  exact ⟨rfl,rfl⟩

theorem atom_fiber {P : Finset (Finset I)} (Y : Finset I) (hs : U ⊆ S) (ht : Disjoint U T)
    (hu : U.card = 2*l^2) (hp : ∀ X ∈ P, count X S + w = count X T + k) :
    l*(P.filter fun X => X \ U = Y).card ≤ 2^U.card := by
  let a := count Y T + k - (count Y S + w)
  let f := fun X : Finset I => X ∩ U
  have hi : Set.InjOn f (↑(P.filter fun X => X \ U = Y)) := by
    intro X hx Z hz he
    rw [← decompose X U,← decompose Z U,(mem_filter.mp hx).2,(mem_filter.mp hz).2]
    exact congrArg (fun Q => Y ∪ Q) he
  have hc : (P.filter fun X => X \ U = Y).image f ⊆ powersetCard a U := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨he₁,he₂⟩ := sides hs ht he
    refine mem_powersetCard.mpr ⟨inter_subset_right,?_⟩
    have := hp X hx
    unfold f a
    omega
  rw [← card_image_of_injOn hi]
  apply (Nat.mul_le_mul_left l (card_le_card hc)).trans
  rw [card_powersetCard,hu]
  exact atom _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
