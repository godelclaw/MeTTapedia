import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandNeighbors

/-!
# A projection with bounded collision counts outside a small exceptional set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


variable [Fintype J]

def hits (G : Finset I) (Z : I → Finset J) (i : I) (l w : ℕ) (X : Finset J) :=
  ((G \ near G Z i l).filter fun j => X ∈ close (Z i) (Z j) w).card

theorem hits_total (G : Finset I) (Z : I → Finset J) (i : I) (l w : ℕ) :
    l*(∑ X, hits G Z i l w X) ≤ G.card*(2*w*Fintype.card (Finset J)) := by
  let H := G \ near G Z i l
  have he : (∑ X, hits G Z i l w X) = ∑ j ∈ H, (close (Z i) (Z j) w).card := by
    unfold hits
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← card_filter]
    simp
  rw [he,mul_sum]
  have hx (j) (hj : j ∈ H) : 2*l^2 ≤ (Z i \ Z j).card :=
    le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  apply (sum_le_sum (s := H) fun j hj => interval (hx j hj) w).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

theorem overloaded (Z : I → Finset J) (i : I) (hu : 0 < u) (hl : 0 < l)
    (hb : G.card ≤ b*u) (hg : g*b*w ≤ l) :
    g*(univ.filter fun X => 2*u < hits G Z i l w X).card ≤
      (univ : Finset (Finset J)).card := by
  let P := univ.filter fun X => 2*u < hits G Z i l w X
  have hh : P.card*(2*u) ≤ ∑ X, hits G Z i l w X := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ P))
    exact sum_le_sum fun X hx => (mem_filter.mp hx).2.le
  rw [card_univ]
  apply le_of_mul_le_mul_right _ (show 0 < 2*u*l by positivity)
  calc
    _ = g*(l*(P.card*(2*u))) := by unfold P; ring
    _ ≤ g*(b*u*(2*w*Fintype.card (Finset J))) :=
      Nat.mul_le_mul_left _ (((Nat.mul_le_mul_left l hh).trans (hits_total ..)).trans
        (Nat.mul_le_mul_right _ hb))
    _ = Fintype.card (Finset J)*(2*u*(g*b*w)) := by ring
    _ ≤ _ := by gcongr

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
