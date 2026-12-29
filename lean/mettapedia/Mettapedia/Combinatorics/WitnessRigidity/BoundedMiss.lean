import Mettapedia.Combinatorics.WitnessRigidity.BoundedBuckets

/-!
# Squaring the one-round failure count removes all rounding effects
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}


theorem designated (hm : 0 < m) (e : Y ↪ Seat B m) (S : Finset Y) (T : Finset (Fin B)) :
    (insidePerms (S.map e) (seats m T)).card * B^S.card ≤
    Fintype.card (Round B m) * T.card^S.card := by
  have he := sample (S.map e) (seats m T)
  rw [card_map,show Fintype.card (Seat B m) = B*m by simp [Seat],
    show (seats m T).card = T.card*m by simp [seats],mul_pow,mul_pow,← mul_assoc,← mul_assoc] at he
  exact Nat.le_of_mul_le_mul_right he (pow_pos hm _)

theorem one (hm : 0 < m) (e : Y ↪ Seat B m) (S : Finset Y)
    (hs : S.card ≤ B) :
    (miss e S).card^2 * B^S.card ≤ Fintype.card (Round B m)^2 * (2*S.card)^S.card := by
  let N := Fintype.card (Round B m)
  let j := S.card/2
  have hj : 2*j ≤ S.card := by unfold j;omega
  have hh : (miss e S).card * B^S.card ≤ B.choose j * (N * j^S.card) := by
    have hc : (univ.powersetCard j : Finset (Finset (Fin B))).card = B.choose j := by simp
    rw [← hc]
    apply SkipHosts.union_bound
    intro T ht
    simpa only [(mem_powersetCard.mp ht).2] using designated hm e S T
  by_cases hb : B = 0
  · have hh' : S.card = 0 := by omega
    simpa only [hh',pow_zero,mul_one] using Nat.pow_le_pow_left
      (show (miss e S).card ≤ Fintype.card (Round B m) from card_le_univ _) 2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hb) S.card)
  calc
    _ = ((miss e S).card * B^S.card)^2 := by ring
    _ ≤ (B.choose j * (N * j^S.card))^2 := Nat.pow_le_pow_left hh _
    _ = N^2 * (B.choose j * j^S.card)^2 := by ring
    _ ≤ N^2 * ((2*S.card)^S.card * B^S.card) :=
      Nat.mul_le_mul_left _ (small_image hj (by omega))
    _ = _ := (mul_assoc _ _ _).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
