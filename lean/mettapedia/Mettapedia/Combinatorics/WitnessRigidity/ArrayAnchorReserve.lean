import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorSeparate

/-!
# Reserving test positions at every rank threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}


def prior (b h e : ℕ) := (e-(cut b h+1))^2

def step (b h e : ℕ) := demand b h e - prior b h e

theorem add_step (b h e : ℕ) : prior b h e + step b h e = demand b h e := by
  apply Nat.add_sub_of_le
  unfold prior demand
  exact Nat.pow_le_pow_left (by omega) _

theorem prior_next (b h e : ℕ) : prior b h (e+1) = demand b h e := by
  simp [prior,demand]

def positions (D : Finset (Fin r)) (b l t e : ℕ) :=
  allowed D b l e ×ˢ (univ : Finset (Fin t))

theorem enough (D : Finset (Fin r)) (hb : b = 6*p)
    (hl : b^2 < l) (he : e < b) (hd : 1 ≤ D.card)
    (hs : Slots b r l t w) (F : Finset (Mask r l × Fin t))
    (hf : F.card ≤ w*prior b D.card e)
    (hm : ∀ x ∈ F, ∃ f < e, x.1 ∈ allowed D b l f) :
    w*step b D.card e ≤ (positions D b l t e \ F).card := by
  by_cases hu : D.card ≤ 3
  · have hc : w*quota b D.card e ≤ (positions D b l t e).card := by
      rw [positions,card_product,card_univ,Fintype.card_fin]
      exact available D hb hl he hd hu hs
    have hg := congrArg (w * ·) (add_step b D.card e)
    by_cases h : D.card = 1
    · have he' : Disjoint (positions D b l t e) F := by
        apply disjoint_left.mpr
        intro x hx hh
        obtain ⟨f,hf,hx'⟩ := hm x hh
        exact disjoint_left.mp (one_disjoint h hf) hx' (mem_product.mp hx).1
      rw [sdiff_eq_self_of_disjoint he']
      have ht : step b D.card e ≤ quota b D.card e := by
        simp [step,demand,prior,cut,quota,h]
        cases e <;> simp
        nlinarith
      exact (Nat.mul_le_mul_left _ ht).trans hc
    rw [quota,ite_eq_right h] at hc
    have ht := card_sdiff_add_card_inter (positions D b l t e) F
    have hm' := card_le_card (inter_subset_right (s₁ := positions D b l t e) (s₂ := F))
    linarith
  have hc : b ≤ cut b D.card := by
    unfold cut
    have := Nat.mul_le_mul_right (b/3) (show 3 ≤ D.card-1 by omega)
    omega
  simp [step,demand,Nat.sub_eq_zero_of_le (he.le.trans hc)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
