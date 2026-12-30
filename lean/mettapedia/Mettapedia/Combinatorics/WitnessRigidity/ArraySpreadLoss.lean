import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadFragment

/-!
# Bounding the losses of a single fragment over all masks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}

variable [Fintype J]

def discard (A : Finset I) (F : I → Finset J) (W : Finset J) (k : ℕ) :=
  A.filter fun i => k/2 < (shrink A F W i).card

omit [NeZero b] [Fintype J] in
theorem accounting (A : Finset I) (F : I → Finset J) (W : Finset J) (k : ℕ) :
    (keep A F W k).card + (discard A F W k).card = A.card := by
  simpa only [keep,discard,not_le] using
    A.card_filter_add_card_filter_not (fun i => (shrink A F W i).card ≤ k/2)

def hit (Z F : I → Finset J) (A : Finset I) (k : ℕ) (f : J → Fin b) (i : I) :=
  k/2 < (Z i ∩ pick A F (mask f)).card

theorem Residual.forced_hit (h : Residual G Z A F U k)
    (hi : i ∈ discard A F (mask f) k) : hit Z F A k (force (F i) f) i := by
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  rw [hit,forced]
  exact h₁.trans_le (card_le_card (subset_inter ((shrink_sub hi).trans (h.sub i hi))
    sdiff_subset))

theorem Residual.loss_one (h : Residual G Z A F U k) (hi : i ∈ A) :
    (univ.filter fun f : J → Fin b => k/2 < (shrink A F (mask f) i).card).card ≤
      b^k * (univ.filter fun f : J → Fin b => hit Z F A k f i).card := by
  apply le_trans _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (NeZero.pos b) (h.rank _ hi)))
  apply le_trans _ (force_le (F i) fun f : J → Fin b => hit Z F A k f i)
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,h.forced_hit (mem_filter.mpr ⟨hi,(mem_filter.mp hf).2⟩)⟩

omit [NeZero b] [Fintype J] in
theorem transpose_count {D : Type} [Fintype D] (A : Finset I) (P : D → I → Prop) :
    ∑ f, (A.filter (P f)).card =
    ∑ i ∈ A, (univ.filter fun f => P f i).card := by
  simp_rw [card_filter]
  exact sum_comm

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
