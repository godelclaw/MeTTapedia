import Mettapedia.Combinatorics.WitnessRigidity.AddressMixReread

/-!
# Linear input length, cubic scan size and an explicit ratio
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {b k q d n m r : ℕ}

theorem round (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ k ≤ b ∧ b < 2^k ∧ 2^k ≤ 2*b := by
  refine ⟨Nat.log 2 b+1,by omega,Nat.log_lt_self 2 hb.ne',
    Nat.lt_pow_succ_log_self (by decide) b,?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hb.ne'
  omega

theorem raw (hb : 0 < b) (hk : k ≤ b) (hq : b < q) (hu : q ≤ 2*b)
    (hd : d = k + 2*q) (hn : n = b+k+500*d) (hm : m = n*(8*q^2)+(b+2)) :
    n+b ≤ 2503*b ∧ m ≤ 80200*b^3 ∧ 2*m ≤ 321*((25*d+1)*q^2) := by
  have he : b+2 ≤ d*q^2 := by
    have hh := Nat.mul_le_mul_left d (show 1 ≤ q^2 by exact one_le_pow₀ (by omega))
    omega
  have hs : m ≤ 4009*d*q^2 := by
    calc
      _ ≤ (501*d)*(8*q^2)+(d*q^2) := by rw [hm];gcongr;omega
      _ = _ := by ring
  refine ⟨by omega,?_,?_⟩
  · calc
      _ ≤ 4009*d*q^2 := hs
      _ ≤ 4009*(5*b)*(2*b)^2 := by gcongr;omega
      _ ≤ 80200*b^3 := by ring_nf;omega
  · rw [mul_assoc 4009] at hs
    rw [add_mul,one_mul,mul_assoc 25]
    omega

theorem ratio (hc : 2*m ≤ 321*((25*d+1)*q^2)) (hq : q = 2^k)
    (hr : (25*d+1)*2^(b+k)*q ≤ r*2) : m*2^b ≤ 321*r := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2*m*2^b := by ring
    _ ≤ 321*((25*d+1)*q^2)*2^b := Nat.mul_le_mul_right _ hc
    _ = 321*((25*d+1)*2^(b+k)*q) := by rw [pow_add,← hq];ring
    _ ≤ 321*(r*2) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
