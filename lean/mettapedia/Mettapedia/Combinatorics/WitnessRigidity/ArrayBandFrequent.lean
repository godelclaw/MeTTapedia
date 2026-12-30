import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandCapacity

/-!
# Selecting a prescribed number of the most frequent labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


theorem frequent (P : Finset I) (f : I → ℕ) (hs : s ≤ P.card) :
    ∃ D ⊆ P, D.card = s ∧ s*(∑ i ∈ P, f i) ≤ P.card*(∑ i ∈ D, f i) := by
  by_cases hz : s = 0
  · exact ⟨∅,by simp [hz]⟩
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases hs.eq_or_lt with he|hl
    · exact ⟨P,Subset.rfl,he.symm,by rw [he]⟩
    obtain ⟨i,hi,hh⟩ := P.exists_min_image f (card_pos.mp (by omega))
    have hc := card_erase_add_one hi
    have hp : 0 < (P.erase i).card := by omega
    obtain ⟨D,hd,he,hk⟩ := ih _ (erase_ssubset hi) (by omega)
    refine ⟨D,hd.trans (erase_subset ..),he,?_⟩
    have hm : P.card * f i ≤ ∑ j ∈ P, f j := by
      simpa using sum_le_sum hh
    have hx : (P.erase i).card * (∑ j ∈ P, f j) ≤ P.card * (∑ j ∈ P.erase i, f j) := by
      have ha := sum_erase_add _ f hi
      have hb := congrArg (· * (∑ j ∈ P, f j)) hc
      have hd' := congrArg (P.card * ·) ha
      linarith
    apply le_of_mul_le_mul_left _ hp
    linarith [Nat.mul_le_mul_left s hx,Nat.mul_le_mul_left P.card hk]

theorem heaviest (H : Finset I) (z : I → Fin b × Fin b) (hs : s ≤ b^2) :
    ∃ D, D.card = s ∧ s*H.card ≤ b^2*(chosen H z D).card := by
  let f := fun a => (H.filter fun i => z i = a).card
  have he : (univ : Finset (Fin b × Fin b)).card = b^2 := by simp [pow_two]
  obtain ⟨D,_,hd,hl⟩ := frequent univ f (hs.trans he.ge)
  have ht : ∑ a, f a = H.card :=
    (card_eq_sum_card_fiberwise (f := z) fun _ _ => mem_univ _).symm
  have hk : ∑ a ∈ D, f a = (chosen H z D).card := by
    have hh : ∀ i ∈ chosen H z D, z i ∈ D := fun _ hi => (mem_filter.mp hi).2
    rw [card_eq_sum_card_fiberwise hh]
    apply sum_congr rfl
    intro a ha
    unfold f chosen
    congr 1
    ext i
    by_cases h : z i = a <;> simp [h,ha]
  rw [ht,he,hk] at hl
  exact ⟨D,hd,hl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
