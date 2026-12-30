import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPrice

/-!
# Packing all groups with a uniform additive allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


theorem overhead (hb : 2 ≤ b) (hu : b ≤ u) (hs : s ≤ b^2) :
    0 < u/b ∧ 2*(4*u)+(s+1+2*b)*(u/b) ≤ (s+20*b)*(u/b) ∧
      (s+20*b)*(u/b) ≤ 20*b*u := by
  have hp : 0 < b := by omega
  have hk : 1 ≤ u/b := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have he := Nat.mod_add_div u b
  have ht := Nat.mod_lt u hp
  have hh : u ≤ 2*b*(u/b) := by
    have := Nat.mul_le_mul_left b hk
    linarith
  refine ⟨hk,?_,?_⟩
  · linarith [Nat.mul_le_mul_right (u/b) hb]
  have hs' : s+20*b ≤ 20*b*b := by nlinarith
  exact (Nat.mul_le_mul_right (u/b) hs').trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le u b))

theorem packed (hb : 2 ≤ b) (hu : b ≤ u) (hn : H.card ≤ b^2*u)
    (hi : Internal H V f) (hd : Proper V H z) (hh : ∀ x, (group H f x).card ≤ 4*u) :
    ∃ A, Partial V H u A ∧ A.card ≤ price b u H.card + 20*b := by
  obtain ⟨D,he,hc⟩ := effective H z (by omega) hn
  obtain ⟨hk,ht,hg⟩ := overhead hb hu (priced hn).2
  apply capacity (D := D) hi hd hk
  · intro x
    rw [he]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hh x)) _).trans ht
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
