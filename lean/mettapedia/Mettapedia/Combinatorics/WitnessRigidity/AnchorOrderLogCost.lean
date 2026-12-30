import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPeak

/-!
# Comparing both finite bounds at double powers of two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Growth

open Sieve Filter Topology Real

def tower (m : ℕ) := 2^(2^m : ℕ)
def pad (m : ℕ) := Nat.clog 2 m + 6
def reach (m : ℕ) := m + pad m
def low (m : ℕ) := m - pad m

theorem pad_exp (m : ℕ) : 64*m ≤ 2^pad m := by
  rw [pad,add_comm,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) m)

theorem reach_exp (hm : 6 ≤ m) : 8*reach m*(2^m+1) ≤ 2^reach m := by
  have hc : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have he : reach m ≤ 3*m := by unfold reach pad; omega
  calc
    _ ≤ 8*(3*m)*(2^m*2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (by linarith [show 0 < 2^m by positivity])
    _ ≤ 2^m * (64*m) := by linarith [Nat.zero_le (m*2^m)]
    _ ≤ 2^reach m := by
      rw [reach,pow_add]
      exact Nat.mul_le_mul_left _ (pad_exp m)

theorem low_exp (hm : pad m ≤ m) : (2^low m)^(8*2^low m : ℕ) ≤ tower m := by
  have hl : low m ≤ m := Nat.sub_le _ _
  rw [← pow_mul,tower]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 2^low m * (8*low m) := by ring
    _ ≤ 2^low m * 2^pad m := Nat.mul_le_mul_left _ (by have := pad_exp m; omega)
    _ = 2^m := by rw [← pow_add,low,Nat.sub_add_cancel hm]

theorem bounds (hm : 7 ≤ low m) :
    2^low m ≤ peak (tower m) ∧ peak (tower m) ≤ width (16*reach m) * 2^reach m := by
  have h : 7 ≤ m := by unfold low at hm; omega
  exact ⟨lower (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    (low_exp (by unfold low at hm; omega)),upper (by unfold reach; omega)
      (reach_exp (by omega))⟩

end Growth

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
