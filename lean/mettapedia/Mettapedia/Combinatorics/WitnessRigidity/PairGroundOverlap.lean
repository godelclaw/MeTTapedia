import Mettapedia.Combinatorics.WitnessRigidity.PairGroundIndex

/-!
# Bounding the number of tails touched by any given set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : Finset I → Finset I}

def touched (G : Finset (Finset I)) (C : Finset I → Finset I) (X : Finset I) :=
  G.filter fun A => (external G C A ∩ X).Nonempty

theorem touched_bound (G : Finset (Finset I)) (C : Finset I → Finset I) (X : Finset I) :
    (touched G C X).card ≤ (X \ core G).card + excess G C := by
  let F := external G C
  have hs : G.biUnion F ⊆ (X \ core G) ∪ G.biUnion (fun A => F A \ X) := by
    intro i hi
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hi
    by_cases hn : i ∈ X
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,(mem_sdiff.mp hx).2⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,ha,mem_sdiff.mpr ⟨hx,hn⟩⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hl : (touched G C X).card ≤ ∑ A ∈ G, (F A ∩ X).card := by
    have hh := sum_le_sum (f := fun _ => 1) (g := fun A => (F A ∩ X).card)
      (s := touched G C X) fun _ ha => card_pos.mpr (mem_filter.mp ha).2
    simpa using hh.trans (sum_le_sum_of_subset (filter_subset _ _))
  have hu : (∑ A ∈ G, (F A ∩ X).card) + (∑ A ∈ G, (F A \ X).card) =
      ∑ A ∈ G, (F A).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => card_inter_add_card_sdiff _ _
  change (touched G C X).card ≤ (X \ core G).card +
    ((∑ A ∈ G, (F A).card) - (G.biUnion F).card)
  omega

theorem extensions (hg : G = U.powersetCard t) (hs : S ⊆ U) (hc : S.card < t)
    (hu : t < U.card) : U.card-S.card ≤ (link G S).card := by
  have hl : U.card-S.card ≤ (U \ S).card.choose (t-S.card) := by
    rw [card_sdiff_of_subset hs]
    exact binom_linear (by omega) (by omega)
  apply hl.trans
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun Z => Z ∪ S) ?_ ?_
  · intro Z hz
    obtain ⟨hz,he⟩ := mem_powersetCard.mp hz
    have hd : Disjoint Z S := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hz hi)).2
    refine mem_link.mpr ⟨?_,subset_union_right⟩
    rw [hg]
    refine mem_powersetCard.mpr ⟨union_subset (hz.trans sdiff_subset) hs,?_⟩
    rw [card_union_of_disjoint hd]
    omega
  intro A ha B hb he
  have eq (Z) (hz : Z ∈ (U \ S).powersetCard (t-S.card)) : (Z ∪ S) \ S = Z := by
    have hh (i) (hi : i ∈ Z) := (mem_sdiff.mp ((mem_powersetCard.mp hz).1 hi)).2
    ext i
    simp only [mem_sdiff,mem_union]
    grind
  exact (eq A ha).symm.trans ((congrArg (· \ S) he).trans (eq B hb))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
