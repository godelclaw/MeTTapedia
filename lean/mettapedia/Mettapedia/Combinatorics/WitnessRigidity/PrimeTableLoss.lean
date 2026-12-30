import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableFamily

/-!
# Tracking the contribution of the initial scan, the lookup and the two margins
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {b k q p w s m r : ℕ}

theorem margins (hs : 1 ≤ s) (hw : s*(2*(q+2)+2) ≤ p) :
    2*(q+2) ≤ p := by
  have hh := Nat.mul_le_mul_right (2*(q+2)+2) hs
  omega

theorem estimate (hs : 1 ≤ s) (hw : s*(2*(q+2)+2) ≤ p) :
    (s-1)*(p+1)*p ≤ s*(p-1)*(p-2*(q+2)) := by
  have hm := margins hs hw
  have he : (s-1)+1 = s := Nat.sub_add_cancel hs
  have hh : (p-1)+1 = p := Nat.sub_add_cancel (by omega)
  have hc : (p-2*(q+2))+2*(q+2) = p := Nat.sub_add_cancel hm
  have ha : s*(p-1)*(p-2*(q+2)) + p*(s*(2*(q+2)+2)) =
      (s-1)*(p+1)*p + p*(p+1) + s*(2*(q+2)) := by
    linear_combination (p+1)*p * he.symm + s*(p-2*(q+2)) * hh + s*p * hc + s * hc.symm
  have := Nat.mul_le_mul_left p hw
  nlinarith

theorem wide (hp : 0 < p) : 2*p ≤ WalkMix.width p := by
  have he : 1 ≤ p^8 := one_le_pow₀ hp
  rw [WalkMix.width,WalkMix.steps,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem states (hb : b < q) (hk : k ≤ b) (hp : 3*b+2 ≤ w)
    (hm : m = (b+k+p*w)*(q*p^2)+(b+2)) (ht : 0 < p) :
    m ≤ ((p+1)*w)*(q*p^2) := by
  have he : b+2 ≤ (b+2)*(q*p^2) :=
    Nat.le_mul_of_pos_right _ (by have : 0 < q := (by omega);positivity)
  calc
    _ ≤ (b+k+p*w)*(q*p^2)+(b+2)*(q*p^2) := by rw [hm];gcongr
    _ = (b+k+p*w+(b+2))*(q*p^2) := (add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [add_mul,one_mul];omega)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
