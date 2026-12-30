import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleInformation

/-!
# A finite upper bound for balanced directed separation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def digits (n : ℕ) (x : ℝ) := ⌈log n / log x⌉₊

theorem layers (p k : ℕ) : p^k ≤ ((p+1)*k).choose k := by
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hh : p*k ≤ (p+1)*k + 1 - k := by rw [add_mul,one_mul]; omega
  have he : (p:ℝ)^k * k.factorial ≤ (((p+1)*k+1-k:ℕ):ℝ)^k := by
    exact_mod_cast (calc
      p^k * k.factorial ≤ p^k*k^k := Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
      _ = (p*k)^k := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left hh _)
  exact_mod_cast ((le_div_iff₀ hf).mpr he).trans (Nat.pow_le_choose k ((p+1)*k))

theorem enough_digits (hn : 0 < n) (hx : 1 < x) :
    n ≤ ⌈x⌉₊^digits n x := by
  have hp := Real.log_pos hx
  have he := (div_le_iff₀ hp).mp (Nat.le_ceil (log n / log x))
  have hh : (n:ℝ) ≤ x^digits n x := by
    rw [← Real.exp_log (by linarith : 0 < x),← Real.exp_nat_mul]
    rw [Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))] at he
    simpa [Real.log_exp,digits] using he
  exact_mod_cast hh.trans (pow_le_pow_left₀ (by linarith) (Nat.le_ceil x) _)

theorem separator (hn : 0 < n) (hu : 0 < u) (hx : 1 < ratio n u) :
    TwoFamilies.limit n u ≤ (⌈ratio n u⌉₊+1)*digits n (ratio n u) := by
  let k := digits n (ratio n u)
  let p := ⌈ratio n u⌉₊
  have hh : 1 ≤ p := by
    exact_mod_cast (show (1:ℝ) ≤ p from hx.le.trans (Nat.le_ceil _))
  have hg : n ≤ p*u := by
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (u:ℝ))).mp (Nat.le_ceil (ratio n u))
  apply Nat.sInf_le
  refine ⟨k,?_,?_,(enough_digits hn hx).trans (layers p k)⟩
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (p*u)*k := Nat.mul_le_mul_right _ hg
    _ = p*k*u := by ring
    _ ≤ (p+1)*k*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ p))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
