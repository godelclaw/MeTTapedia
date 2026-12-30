import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionTradeoff

/-!
# Simultaneous equality at every budget in the balanced family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {I J K : Type} {S A B : Finset I} {T U F : Finset J} {R : I → J → Prop}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem envelope (hr : r ≤ n) (q t : ℕ) :
    max (q*n-q*t) (q*n+r-(q+1)*t) = q*(n-t)+(r-t) := by
  rw [Nat.mul_sub,add_mul,one_mul]
  rcases le_total t n with ht|ht
  · have := Nat.mul_le_mul_left q ht
    omega
  have := Nat.mul_le_mul_left q ht
  omega

theorem Hits.balanced (h : Hits A R T) (he : A.card = q*optimum A R + r)
    (hr : r ≤ optimum A R) (t : ℕ) :
    remaining A R t ≤ q*(optimum A R-t)+(r-t) := by
  have hh := h.upper q t
  rwa [he,envelope hr] at hh

theorem group_exact (hs : U ⊆ T) (hq : 0 < q) (t : ℕ) :
    remaining (groups T U q) first t = q*(T.card-t)+(U.card-t) := by
  have ho := group_optimum hs hq
  refine le_antisymm ?_ ?_
  · rw [← ho]
    apply (group_hits hs q).balanced
    · rw [ho,group_card]
    rw [ho]
    exact card_le_card hs
  obtain ⟨F,hF,he⟩ := minimizer (groups T U q) first t
  rw [← he,exposure,group_card]
  have hf (B : Finset J) : B.card-t ≤ (B \ F).card :=
    le_trans (Nat.sub_le_sub_left hF _) (le_card_sdiff F B)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hf T)) (hf U)

theorem extremal (hr : r ≤ n) (hq : 0 < q) :
    ∃ (I J : Type) (A : Finset I) (R : I → J → Prop) (T : Finset J),
      Hits A R T ∧ A.card = q*n+r ∧ optimum A R = n ∧
        ∀ t, remaining A R t = q*(n-t)+(r-t) := by
  have hh := range_mono hr
  refine ⟨ℕ × ℕ,ℕ,groups (range n) (range r) q,first,_,group_hits hh q,?_,?_,?_⟩
  · rw [group_card,card_range,card_range]
  · rw [group_optimum hh hq,card_range]
  intro t
  rw [group_exact hh hq,card_range,card_range]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
