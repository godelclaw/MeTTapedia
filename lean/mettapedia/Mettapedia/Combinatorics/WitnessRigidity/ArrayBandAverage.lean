import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandInterval

/-!
# A finite choice of a test with few exceptional objects
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


theorem low_count (G : Finset I) (P : Finset J) (hp : P.Nonempty)
    (F : I → J → Prop) [∀ i, DecidablePred (F i)]
    (hs : ∀ i ∈ G, g * (P.filter (F i)).card ≤ P.card) :
    ∃ x ∈ P, g * (G.filter fun i => F i x).card ≤ G.card := by
  let c := fun x => g * (G.filter fun i => F i x).card
  obtain ⟨x,hx,hmin⟩ := P.exists_min_image c hp
  refine ⟨x,hx,?_⟩
  apply le_of_mul_le_mul_left _ (card_pos.mpr hp)
  have he : ∑ y ∈ P, c y = ∑ i ∈ G, g * (P.filter (F i)).card := by
    simp only [c,card_filter,← mul_sum]
    rw [sum_comm]
  calc
    _ = ∑ _y ∈ P, c x := by simp [c]
    _ ≤ ∑ y ∈ P, c y := sum_le_sum hmin
    _ ≤ ∑ _i ∈ G, P.card := he.trans_le (sum_le_sum hs)
    _ = _ := by simp [mul_comm]

theorem boundary (G : Finset I) (f : I → ℕ) (hw : 0 < w) (hg : g*b ≤ w) :
    ∃ a : ℕ, g*(G.filter fun i => (f i+a)%w < b).card ≤ G.card := by
  have hp : (range w).Nonempty := nonempty_range_iff.mpr hw.ne'
  let F := fun i a => (f i+a)%w < b
  have hc (i) (_ : i ∈ G) : g*((range w).filter (F i)).card ≤ (range w).card := by
    let h := fun a => (f i+a)%w
    have hi : Set.InjOn h (↑((range w).filter (F i))) := by
      intro a ha b hb he
      exact (Nat.ModEq.add_left_cancel' (f i) (show f i+a ≡ f i+b [MOD w] from he)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
    have ht : ((range w).filter (F i)).image h ⊆ range b := by
      intro k hk
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (mem_filter.mp ha).2
    rw [← card_image_of_injOn hi,card_range]
    exact (Nat.mul_le_mul_left _ ((card_le_card ht).trans_eq (card_range _))).trans hg
  obtain ⟨a,_,hh⟩ := low_count G _ hp F hc
  exact ⟨a,hh⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
