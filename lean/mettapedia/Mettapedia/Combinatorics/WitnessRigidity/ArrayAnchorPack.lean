import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorReserve

/-!
# Disjoint positions for all levels of one support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}


structure Packing (D : Finset (Fin r)) (b w n : ℕ)
    (F : ℕ → Finset (Mask r l × Fin t)) : Prop where
  size : ∀ e < n, (F e).card = w*step b D.card e
  inside : ∀ e < n, ∀ x ∈ F e, x.1 ∈ allowed D b l e
  free : ∀ e < n, ∀ f < e, Disjoint (F f) (F e)

theorem used (b h n : ℕ) :
    ∑ e ∈ range n, step b h e = prior b h n := by
  induction n with
  | zero => simp [prior]
  | succ n ih => rw [sum_range_succ,ih,prior_next,add_step]

theorem pack (D : Finset (Fin r)) (hb : b = 6*p)
    (hl : b^2 < l) (hd : 1 ≤ D.card)
    (hs : Slots b r l t w) (hn : n ≤ b) :
    ∃ F : ℕ → Finset (Mask r l × Fin t), Packing D b w n F := by
  induction n with
  | zero => exact ⟨fun _ => ∅,⟨by simp,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih (by omega)
    let T := (range n).biUnion F
    have hc : T.card ≤ w*prior b D.card n := by
      apply card_biUnion_le.trans
      rw [← used,mul_sum]
      exact sum_le_sum fun e he => (hF.size _ (mem_range.mp he)).le
    have hm : ∀ x ∈ T, ∃ f < n, x.1 ∈ allowed D b l f := by
      intro x hx
      obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
      exact ⟨f,mem_range.mp hf,hF.inside _ (mem_range.mp hf) _ hx⟩
    obtain ⟨R,hr,he⟩ := exists_subset_card_eq (enough D hb hl hn hd hs T hc hm)
    let B := fun i => if i = n then R else F i
    have hh (i : ℕ) (hi : i < n) : B i = F i := by simp [B,hi.ne]
    have hn' : B n = R := by simp [B]
    refine ⟨B,⟨?_,?_,?_⟩⟩
    · intro e he'
      rcases (Nat.le_of_lt_succ he').eq_or_lt with rfl|h
      · rwa [hn']
      rw [hh e h,hF.size e h]
    · intro e he'
      rcases (Nat.le_of_lt_succ he').eq_or_lt with rfl|h
      · rw [hn']
        exact fun x hx => (mem_product.mp (mem_sdiff.mp (hr hx)).1).1
      rw [hh e h]
      exact hF.inside e h
    intro e he' f hf
    rw [hh f (by omega)]
    rcases (Nat.le_of_lt_succ he').eq_or_lt with rfl|h
    · rw [hn']
      exact disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp (hr hx')).2 (mem_biUnion.mpr ⟨_,mem_range.mpr hf,hx⟩)
    rw [hh e h]
    exact hF.free e h f hf

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
