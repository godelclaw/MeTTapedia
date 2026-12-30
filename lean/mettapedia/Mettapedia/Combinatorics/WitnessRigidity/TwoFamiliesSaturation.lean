import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPenalty

/-!
# Saturation forces a matching of full-size edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

structure Saturated (G H : Finset (Finset I)) (a b : ℕ) : Prop where
  pos : 0 < a
  rank : ∀ E ∈ G, E.card ≤ a
  minimal : ∀ T ∈ H, Minimal G T
  cap : ∀ T ∈ H, T.card ≤ b
  mass : (∑ T ∈ H, a^(b-T.card)) = a^b

theorem Saturated.up (h : Saturated G H a b) (c : ℕ) :
    Saturated G H a (b+c) := by
  refine ⟨h.pos,h.rank,h.minimal,fun _ ht => (h.cap _ ht).trans (by omega),?_⟩
  rw [pow_add,← h.mass,sum_mul]
  exact sum_congr rfl fun _ ht => by
    have := h.cap _ ht
    rw [← pow_add]
    congr 1
    omega

theorem Saturated.full (h : Saturated G H a b) : H = blocker G := by
  apply Subset.antisymm (fun _ ht => mem_blocker.mpr (h.minimal _ ht))
  intro T ht
  by_contra hn
  have hh := h.up T.card
  have hm : ∀ S ∈ insert T H, Minimal G S := by
    intro S hs
    rcases mem_insert.mp hs with rfl|hs
    · exact mem_blocker.mp ht
    exact h.minimal _ hs
  have hc : ∀ S ∈ insert T H, S.card ≤ b+T.card := by
    intro S hs
    rcases mem_insert.mp hs with rfl|hs
    · omega
    exact hh.cap _ hs
  have := kraft h.rank hm hc
  rw [sum_insert hn,hh.mass] at this
  have := pow_pos h.pos (b+T.card-T.card)
  omega

theorem Saturated.uniform (h : Saturated G H a b) (he : E ∈ G) :
    E.card = a := by
  have hh := h.up 2
  have hm := kraft_two h.rank h.minimal hh.cap he he
  rw [hh.mass,inter_self,sdiff_self,bot_eq_empty,card_empty,zero_mul,add_zero] at hm
  have hx : a * (a*a^b) ≤ E.card * (a*a^b) := by
    rw [← mul_assoc E.card,show a * (a*a^b) = a^(b+2) by ring]
    exact hm
  exact le_antisymm (h.rank _ he)
    (le_of_mul_le_mul_right hx (Nat.mul_pos h.pos (pow_pos h.pos _)))

theorem Saturated.disjoint (h : Saturated G H a b) :
    (G : Set (Finset I)).Pairwise Disjoint := by
  intro X hx Y hy hn
  have hlt : (X ∩ Y).card < a := by
    by_contra! hge
    have hu := eq_of_subset_of_card_le inter_subset_left ((h.rank _ hx).trans hge)
    have hv := eq_of_subset_of_card_le inter_subset_right ((h.rank _ hy).trans hge)
    exact hn (hu.symm.trans hv)
  have hh := h.up 2
  have hm := penalty h.rank h.minimal hh.cap hx hy
  rw [hh.mass] at hm
  by_contra hd
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
  have hp := card_pos.mpr (show (X ∩ Y).Nonempty from ⟨_,mem_inter.mpr ⟨hi,hi'⟩⟩)
  have := Nat.mul_pos (Nat.mul_pos hp (Nat.sub_pos_of_lt hlt)) (pow_pos h.pos b)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
