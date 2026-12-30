import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorFiber

/-!
# Simultaneous local tables for all support classes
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


def saving (b w : ℕ) (Z : I → Finset J) (z : I → ℕ) (i : I) := score b (Z i).card w z i

structure Tables (V : Finset (Finset I)) (G : Finset I)
    (Z : I → Finset J) (τ : J → Fin r) (z : I → ℕ) (b w k : ℕ)
    (F : Finset J → Mask r l → Fin t → Finset I) : Prop where
  inside : ∀ X ∈ G.image Z, ∀ y c i, i ∈ F X y c →
    i ∈ fiber G Z X ∧ permits (X.image τ) b (level b w (z i)) y
  cap : ∀ X ∈ G.image Z, ∀ y c, (F X y c).card ≤ k
  hit : ∀ X ∈ G.image Z, ∀ i ∈ fiber G Z X, ∀ j, Deficit V i j →
    ∃ y c, i ∈ F X y c ∧ j ∉ F X y c
  cost : ∀ X ∈ G.image Z, b*(∑ y, ∑ c, (F X y c).card) +
    (∑ i ∈ fiber G Z X, saving b w Z z i) ≤ 2*b*(fiber G Z X).card

theorem tables (h : Supports V G Z z u b s) (hi : ∀ X ∈ G.image Z, Set.InjOn τ X)
    (hb : b = 6*p) (hl : b^2+b ≤ l) (hs : Slots b r l t w)
    (hc : 0 < s) (hk : 0 < k) (hw : 0 < w)
    (hm : u+k ≤ w*k) (ht : 2*(u+s*k) ≤ t*k) :
    ∃ F : Finset J → Mask r l → Fin t → Finset I, Tables V G Z τ z b w k F := by
  have he (X) (hx : X ∈ G.image Z) :
      ∃ F : Mask r l → Fin t → Finset I,
        (∀ y c i, i ∈ F y c → i ∈ fiber G Z X ∧ permits (X.image τ) b (level b w (z i)) y) ∧
        (∀ y c, (F y c).card ≤ k) ∧
        (∀ i ∈ fiber G Z X, ∀ j, Deficit V i j → ∃ y c, i ∈ F y c ∧ j ∉ F y c) ∧
        b*(∑ y, ∑ c, (F y c).card) + (∑ i ∈ fiber G Z X, saving b w Z z i)
          ≤ 2*b*(fiber G Z X).card := by
    obtain ⟨hn,hd,hu⟩ := h.size hx
    have hh := card_image_of_injOn (hi X hx)
    have hg : Proper V (fiber G Z X) z := fun i hi j hj hh =>
      (h.ordered i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hh).2.ne
    have hz : ∀ i ∈ fiber G Z X, z i < s^2 := fun i hi => h.width i (mem_filter.mp hi).1
    have ho : ∑ i ∈ fiber G Z X, saving b w Z z i =
        ∑ i ∈ fiber G Z X, score b (X.image τ).card w z i := by
      apply sum_congr rfl
      intro i hi
      rw [saving,(mem_filter.mp hi).2,hh]
    rw [ho]
    exact combined (X.image τ) hb hl (by rw [hh]; exact card_pos.mpr hn)
      (by rw [hh]; exact hd) hs hg hz hc hk hw (by omega) (by omega)
  choose! F hF using he
  exact ⟨F,fun X hx => (hF X hx).1,fun X hx => (hF X hx).2.1,
    fun X hx => (hF X hx).2.2.1,fun X hx => (hF X hx).2.2.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
