import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadLoss

/-!
# Counting all losses without conditioning the spread family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}

variable [Fintype J]

theorem Residual.loss_total (h : Residual G Z A F U k) :
    ∑ f : J → Fin b, (discard A F (mask f) k).card ≤
      b^k * ∑ f : J → Fin b, (collisions G Z k (pick A F (mask f))).card := by
  let P := fun (f : J → Fin b) i => k/2 < (shrink A F (mask f) i).card
  calc
    _ = ∑ i ∈ A, (univ.filter fun f => P f i).card := by
      simpa only [discard,P,card_filter] using transpose_count A P
    _ ≤ ∑ i ∈ A, b^k * (univ.filter fun f : J → Fin b => hit Z F A k f i).card :=
      sum_le_sum fun i hi => h.loss_one hi
    _ = b^k * ∑ f : J → Fin b, (A.filter (hit Z F A k f)).card := by
      rw [← mul_sum,transpose_count A (hit Z F A k)]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      exact sum_le_sum fun f _ => card_le_card fun i hi =>
        mem_filter.mpr ⟨h.active (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem Residual.loss_bound (h : Residual G Z A F U k) (hg : Spread G Z r)
    (hk : 0 < k) (hr : (2*b*q)^2 ≤ r) :
    q * (∑ f : J → Fin b, (discard A F (mask f) k).card) ≤
      Fintype.card (J → Fin b) * G.card := by
  apply (Nat.mul_le_mul_left q (h.loss_total (b := b))).trans
  rw [← mul_assoc,mul_sum]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := (univ : Finset (J → Fin b))) fun f _ => hg.rare (h.pick_le (mask f)) hk hr

theorem Residual.retain (h : Residual G Z A F U k) (hg : Spread G Z r)
    (hk : 0 < k) (hr : (2*b*q)^2 ≤ r) :
    Fintype.card (J → Fin b) * (q*A.card) ≤
      q * (∑ f : J → Fin b, (keep A F (mask f) k).card) + Fintype.card (J → Fin b) * G.card := by
  have he := sum_congr (s₁ := (univ : Finset (J → Fin b))) rfl fun f _ =>
    accounting A F (mask f) k
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at he
  rw [mul_left_comm,← he,mul_add]
  exact Nat.add_le_add_left (h.loss_bound hg hk hr) _

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
