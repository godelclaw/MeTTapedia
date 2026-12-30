import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadTrim

/-!
# A finite joint bound on intersection and the number of distinct members
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable {P Q : Finset I × Finset J} {L : Finset (Finset I × Finset J)}


/-- The first term charges intersections through the cores. The second charges
the available incidences needed to distinguish the residuals. -/
def Joint (n m u d t p l : ℕ) :=
  let s := retained n m u d p
  let z := shortBudget m d t p l
  (p-1)*m*s^2 + p*(l*(s-z))^2 ≤ p*(m*u)^2

variable [Fintype J]

theorem joint (hi : Set.InjOn Z G) (hz : Meeting G Z) (hw : ∀ x, degree G Z x ≤ u)
    (ht : Fintype.card J < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    Joint G.card (Fintype.card J) u d t p l := by
  rcases Nat.eq_zero_or_pos G.card with he|hg
  · simp [Joint,he,retained]
  have hs : low G Z d ⊆ G := filter_subset ..
  have hh : ∀ i ∈ low G Z d, (Z i).card ≤ d := fun _ hi => (mem_filter.mp hi).2
  obtain ⟨L,hL⟩ := packing hh (show 0 < p*rate t by unfold rate; positivity) p G.card
  have ha : Meeting (low G Z d) Z := fun i hi j hj => hz i (hs hi) j (hs hj)
  have he : ∀ x, degree (low G Z d) Z x ≤ u :=
    fun x => (card_le_card (filter_subset_filter _ hs)).trans (hw x)
  have hm := retained_le hL hw hd hp
  have hr := length_le hL hi hg l
  apply le_trans _ (hL.quadratic ht hp ha he)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.mul_le_mul_left l
      (Nat.sub_le_sub_right hm _)).trans hr) _))

theorem Joint.obstruction (hj : Joint n m u d t p l)
    (hs : s ≤ retained n m u d p) (hz : shortBudget m d t p l ≤ v) :
    (p-1)*m*s^2 + p*(l*(s-v))^2 ≤ p*(m*u)^2 :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left l
      (tsub_le_tsub hs hz)) _))).trans hj

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
