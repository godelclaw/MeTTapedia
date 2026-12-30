import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorPanel

/-!
# Incidence counts for the classes of a support map
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {P : Finset (Finset J)} {τ : J → Fin r} {G : Finset I}
variable {F : Finset J → Mask r l → Fin t → Finset I}
variable {Z : I → Finset J} {X Y : Finset J}

variable {z : I → ℕ} {H : Finset I}


def fiber (G : Finset I) (Z : I → Finset J) (X : Finset J) :=
  G.filter fun i => Z i = X

theorem fiber_sum (G : Finset I) (Z : I → Finset J) (f : I → ℕ) :
    ∑ X ∈ G.image Z, ∑ i ∈ fiber G Z X, f i = ∑ i ∈ G, f i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem Z hi) f

theorem fiber_count (G : Finset I) (Z : I → Finset J) :
    ∑ X ∈ G.image Z, (fiber G Z X).card = G.card :=
  (card_eq_sum_card_fiberwise (fun _ hi => mem_image_of_mem Z hi)).symm

theorem fiber_total (G : Finset I) (Z : I → Finset J) (j : J) :
    ∑ X ∈ G.image Z, (if j ∈ X then 2*(fiber G Z X).card else 0) =
      2*(G.filter fun i => j ∈ Z i).card := by
  rw [card_filter,mul_sum,← fiber_sum G Z]
  apply sum_congr rfl
  intro X _
  have hh (i) (hi : i ∈ fiber G Z X) :
      2*(if j ∈ Z i then 1 else 0 : ℕ) = 2*(if j ∈ X then 1 else 0 : ℕ) := by
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl hh,sum_const,smul_eq_mul]
  split <;> simp [*,mul_comm]

structure Supports (V : Finset (Finset I)) (G : Finset I)
    (Z : I → Finset J) (z : I → ℕ) (u b s : ℕ) : Prop where
  nonempty : ∀ i ∈ G, (Z i).Nonempty
  bounded : ∀ i ∈ G, (Z i).card ≤ b
  degree : ∀ j, (G.filter fun i => j ∈ Z i).card ≤ u
  width : ∀ i ∈ G, z i < s^2
  ordered : ∀ i ∈ G, ∀ j ∈ G, Deficit V i j → Z i ⊆ Z j ∧ z i < z j

theorem Supports.size (h : Supports V G Z z u b s) (hx : X ∈ G.image Z) :
    X.Nonempty ∧ X.card ≤ b ∧ (fiber G Z X).card ≤ u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj⟩ := h.nonempty i hi
  refine ⟨h.nonempty i hi,h.bounded i hi,le_trans (card_le_card ?_) (h.degree j)⟩
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,he.symm ▸ hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
