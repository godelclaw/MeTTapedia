import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorTables

/-!
# Nested supports give compatible local tables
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


theorem Tables.compatible (hf : Tables V G Z τ z b w k F) (h : Supports V G Z z u b s)
    (hi : ∀ X ∈ G.image Z, Set.InjOn τ X) (hb : 0 < b) :
    Compatible (G.image Z) τ V G Z F := by
  refine ⟨fun _ h => mem_image_of_mem Z h, hi,?_,?_,?_⟩
  · intro X hx x c i hi'
    exact (mem_filter.mp (hf.inside X hx x c i hi').1).2
  · intro i hi' j hd
    exact hf.hit _ (mem_image_of_mem Z hi') i (mem_filter.mpr ⟨hi',rfl⟩) j hd
  intro X hx Y hy hxy x y c d i j hi' hj' hd
  obtain ⟨hi',hx'⟩ := hf.inside X hx x c i hi'
  obtain ⟨hj',hy'⟩ := hf.inside Y hy y d j hj'
  obtain ⟨hi',he⟩ := mem_filter.mp hi'
  obtain ⟨hj',he'⟩ := mem_filter.mp hj'
  obtain ⟨hs,hz⟩ := h.ordered i hi' j hj' hd
  rw [he,he'] at hs
  have hh : (X.image τ).card < (Y.image τ).card := by
    rw [card_image_of_injOn (hi X hx),card_image_of_injOn (hi Y hy)]
    exact card_lt_card ⟨hs, fun ht => hxy (Subset.antisymm hs ht)⟩
  have hg : 1 ≤ (X.image τ).card := card_pos.mpr ((h.size hx).1.image τ)
  obtain ⟨a,ha,hh⟩ := permits_apart hx' hy' (image_subset_image hs) hh hg
    (level_anti hz.le b w) (level_small hb w _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact ⟨_,mem_inter.mpr ⟨hi,hs hi⟩,hh⟩

theorem Tables.total (hf : Tables V G Z τ z b w k F) :
    b*(∑ X ∈ G.image Z, ∑ y, ∑ c, (F X y c).card) +
      (∑ i ∈ G, saving b w Z z i) ≤ 2*b*G.card := by
  have hc := sum_le_sum hf.cost
  rw [sum_add_distrib,← mul_sum,← mul_sum,fiber_sum,fiber_count] at hc
  exact hc

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
