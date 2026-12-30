import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorCoherent

/-!
# Repairing a family with bounded supports and increasing ranks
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


structure Budget (b r l t w s k u n m a : ℕ) : Prop where
  multiple : ∃ p, b = 6*p
  positive : 0 < b
  digits : b^2+b ≤ l
  slots : Slots b r l t w
  base : 0 < s
  cap : 0 < k
  scale : 0 < w
  primary : u+k ≤ w*k
  secondary : 2*(u+s*k) ≤ t*k
  error : (l^r)^3*(2*n)*(b*(2*u)) ≤ a^2
  total : m+a+l^r*(t*k) ≤ l^r*(t*u)

theorem Supports.repair [Fintype J] (h : Supports V G Z z u b s)
    (hi : ∀ X ∈ G.image Z, Set.InjOn τ X)
    (hB : Budget b r l t w s k u n m a) (hn : G.card ≤ n)
    (hm : 2*b*G.card ≤ b*m + ∑ i ∈ G, saving b w Z z i) :
    ∃ A, Partial V G u A ∧ A.card ≤ l^r*t := by
  obtain ⟨p,hp⟩ := hB.multiple
  have hb := hB.positive
  have hl := hB.digits
  have : NeZero l := ⟨by omega⟩
  obtain ⟨F,hF⟩ := tables h hi hp hl hB.slots hB.base hB.cap hB.scale
    hB.primary hB.secondary
  have hc : ∑ X ∈ G.image Z, ∑ y, ∑ c, (F X y c).card ≤ m := by
    apply le_of_mul_le_mul_left _ hb
    exact Nat.le_of_add_le_add_right (hF.total.trans hm)
  refine (hF.compatible h hi hb).align
    (W := fun X => 2*(fiber G Z X).card)
    (fun X hx => (h.size hx).1) hF.cap ?_ ?_ (fun X hx => (h.size hx).2.1)
    ?_ hB.error ((Nat.add_le_add_right (Nat.add_le_add_right hc _) _).trans hB.total)
  · intro X hx
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,mul_comm b 2]
    exact (Nat.le_add_right ..).trans (hF.cost X hx)
  · intro j
    rw [fiber_total]
    exact Nat.mul_le_mul_left 2 (h.degree j)
  rw [← mul_sum,fiber_count]
  exact Nat.mul_le_mul_left 2 hn

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
