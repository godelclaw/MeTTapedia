import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorRepair

/-!
# The exact trade between excess rank and additional contacts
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


theorem trade (hu : 0 < u) (hn : 0 < n) (hl : k*u ≤ 2*n)
    (hh : n ≤ k*u) (hd : n ≤ d*u) (he : d*n ≤ k^2*u) :
    4*k*n + 2*k*d*u ≤ 3*k^2*u + 3*d*n := by
  rcases le_total (2*k*u) (3*n) with h|h
  · apply le_of_mul_le_mul_right _ hu
    have hg : 3*(k*u)^2+3*n^2 ≥ 6*k*u*n := by
      nlinarith [sq_nonneg ((k:ℤ)*u-n)]
    have hb := congrArg (fun z : ℕ => d*u*z) (Nat.sub_add_cancel h)
    have hc := congrArg (fun z : ℕ => n*z) (Nat.sub_add_cancel h)
    linarith [Nat.mul_le_mul_right (3*n-2*k*u) hd]
  apply le_of_mul_le_mul_right _ hn
  have ha : 4*k*n^2 + 2*k^3*u^2 ≤ 6*k^2*u*n := by
    have ht : 2*n^2 + (k*u)^2 ≤ 3*k*u*n := by
      have hx := congrArg (fun z : ℕ => k*u*z) (Nat.sub_add_cancel hh)
      have hy := congrArg (fun z : ℕ => 2*n*z) (Nat.sub_add_cancel hh)
      linarith [Nat.mul_le_mul_left (k*u-n) hl]
    linarith [Nat.mul_le_mul_left (2*k) ht]
  have hb := congrArg (fun z : ℕ => d*n*z) (Nat.sub_add_cancel h)
  have hc := congrArg (fun z : ℕ => k^2*u*z) (Nat.sub_add_cancel h)
  linarith [Nat.mul_le_mul_right (2*k*u-3*n) he]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
