import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorCopies

/-!
# Allowance for the shift error and load imbalance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem scale_error (hb : 6 ≤ b) (hs : unitSize b ^ 2 ≤ s)
    (hn : n ≤ b^2 * scaleW b s * u) :
    ((alphabet b)^(b^3))^3*(2*n)*(b*(2*u)) ≤ (b*scaleW b s*u)^2 := by
  let w := scaleW b s
  have hh : cells b ^ 2 ≤ s := by
    have hc : cells b ≤ unitSize b :=
      Nat.le_mul_of_pos_left _ (pow_pos (show 0 < b by omega) _)
    exact (Nat.pow_le_pow_left hc _).trans hs
  have h : 4*b*cells b ^ 3 ≤ w := by
    unfold w scaleW
    have ht : 4*b ≤ b^2 := by nlinarith
    linarith [Nat.mul_le_mul (Nat.mul_le_mul_right (cells b) ht) hh]
  change cells b ^ 3*(2*n)*(b*(2*u)) ≤ (b*w*u)^2
  change n ≤ b^2*w*u at hn
  linarith [Nat.mul_le_mul_left (cells b ^ 3*4*b*u) hn,
    Nat.mul_le_mul_right (b^2*w*u^2) h]

theorem local_room (hb : 6 ≤ b) (hs : 0 < s) (hu : b ≤ u) :
    0 < u/b ∧ u+u/b ≤ scaleW b s*(u/b) ∧
      2*(u+s*(u/b)) ≤ copies b s*(u/b) := by
  have hp : 0 < b := by omega
  have hk : 1 ≤ u/b := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hh : u ≤ 2*b*(u/b) := by
    have := Nat.mul_le_mul_left b hk
    linarith [Nat.mod_add_div u b,Nat.mod_lt u hp]
  have hc : 4*b+2*s ≤ copies b s := by
    have he : b ≤ b^3 := by
      exact Nat.le_self_pow (by decide : 3 ≠ 0) _
    unfold copies
    linarith [Nat.mul_le_mul_right s he, Nat.le_mul_of_pos_right b hs,
      Nat.le_mul_of_pos_left s hp, Nat.zero_le (b^4*s)]
  exact ⟨hk,by linarith [Nat.mul_le_mul_right (u/b) (scale_large hb hs).2.1],
    by linarith [Nat.mul_le_mul_right (u/b) hc]⟩

theorem balanced_room (hb : 6 ≤ b) (s u : ℕ) :
    (b+2)*b*scaleW b s*u + b*scaleW b s*u +
      (alphabet b)^(b^3)*(copies b s*(u/b)) ≤
      (alphabet b)^(b^3)*(copies b s*u) := by
  simp only [← mul_assoc,copies_count]
  have hg := Nat.mul_div_le u b
  have hh : (b+14)*b*scaleW b s*(u/b) ≤ (b+14)*scaleW b s*u := by
    linarith [Nat.mul_le_mul_left ((b+14)*scaleW b s) hg]
  linarith [Nat.mul_le_mul_right (scaleW b s*u) hb, Nat.zero_le (scaleW b s*u)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
