import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandFiber

/-!
# Anti-concentration on intervals of integer scores
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


variable [Fintype I]

theorem mass {P : Finset (Finset I)} (hd : 2*l^2 ≤ (S \ T).card)
    (hp : ∀ X ∈ P, count X S + w = count X T + k) :
    l*P.card ≤ Fintype.card (Finset I) := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hd
  have hs : U ⊆ S := hu.trans sdiff_subset
  have ht : Disjoint U T := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hu hi)).2
  have hm : ∀ X ∈ P, X \ U ∈ (Uᶜ : Finset I).powerset :=
    fun X _ => mem_powerset.mpr fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  rw [card_eq_sum_card_fiberwise hm,mul_sum]
  apply (sum_le_sum (fun Y _ => atom_fiber Y hs ht hc hp)).trans
  rw [sum_const,card_powerset,smul_eq_mul,← pow_add,card_compl_add_card,
    Fintype.card_finset]

def close (S T : Finset I) (w : ℕ) :=
  univ.filter fun X => count X S < count X T + w ∧ count X T < count X S + w

theorem interval (hd : 2*l^2 ≤ (S \ T).card) (w : ℕ) :
    l*(close S T w).card ≤ 2*w*Fintype.card (Finset I) := by
  let f := fun X : Finset I => count X S + w - count X T
  have hm : ∀ X ∈ close S T w, f X ∈ range (2*w) := by
    intro X hx
    have := (mem_filter.mp hx).2
    rw [mem_range]
    unfold f
    omega
  rw [card_eq_sum_card_fiberwise hm,mul_sum]
  apply le_trans _ (show (∑ _k ∈ range (2*w), Fintype.card (Finset I)) ≤ _ by simp)
  apply sum_le_sum
  intro k _
  apply mass (k := k) (w := w) hd
  intro X hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have := (mem_filter.mp hx).2
  unfold f at he
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
