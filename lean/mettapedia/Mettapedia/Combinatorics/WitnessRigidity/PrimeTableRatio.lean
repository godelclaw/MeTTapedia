import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableLoss

/-!
# An arbitrarily small relative loss with polynomially many sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead
open scoped Classical

noncomputable section

variable {b k q p w s m r : ℕ}

theorem compare_sizes (hp : 0 < p) (hs : 1 ≤ s) (hw : s*(2*(q+2)+2) ≤ p)
    (hm : m ≤ ((p+1)*WalkMix.width p)*(q*p^2)) (hq : q = 2^k)
    (hr : (p-1)*p^2*Window p q*2^(b+k) ≤ r*p) :
    (s-1)*2^b*m ≤ s*r := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have he : Window p q = (p-2*(q+2))*WalkMix.width p := by
    rw [Window,margin,tsub_mul,mul_assoc 2]
  apply le_trans _ (show s * (r*p) = s*r*p by ring).le
  calc
    _ ≤ (s-1)*2^b*(((p+1)*WalkMix.width p)*(q*p^2))*p := by gcongr
    _ = (s-1)*(p+1)*p * (2^b * WalkMix.width p * q * p^2) := by ring
    _ ≤ s*(p-1)*(p-2*(q+2)) * (2^b * WalkMix.width p * q * p^2) :=
      Nat.mul_le_mul_right _ (estimate hs hw)
    _ = s * ((p-1)*p^2*Window p q*2^(b+k)) := by rw [he,pow_add,← hq];ring
    _ ≤ _ := Nat.mul_le_mul_left s hr

theorem length_bound (hp : 0 < p) (hw : 3*b+2 ≤ WalkMix.width p) (hk : k ≤ b) :
    b+k+p*WalkMix.width p+b ≤ 8*p^10 := by
  have hh : WalkMix.width p ≤ p*WalkMix.width p := Nat.le_mul_of_pos_left _ hp
  have he : 8*p^10 = 2*(p*WalkMix.width p) := by rw [WalkMix.width,WalkMix.steps];ring
  omega

theorem size_bound (hq : q < p) (hm : m ≤ ((p+1)*WalkMix.width p)*(q*p^2)) :
    m ≤ 8*p^13 := by
  calc
    _ ≤ _ := hm
    _ ≤ ((2*p)*WalkMix.width p)*(p*p^2) := by gcongr;omega
    _ = _ := by rw [WalkMix.width,WalkMix.steps];ring

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
