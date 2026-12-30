import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadExponential

/-!
# A logarithmic number of masks suffices at quadratic scale
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


def rounds (x : ℝ) := ⌈3*log x/log 2⌉₊

def constant : ℝ := 6 / log 2 + 3

theorem constant_pos : 0 < constant := by
  have hh : 0 < log 2 := log_pos (by norm_num)
  unfold constant
  positivity

theorem rounds_enough (hx : 1 < x) (hc : C < x) (hm : (m:ℝ) ≤ C*x^2) :
    m < 2^rounds x := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he : x^3 ≤ (2:ℝ)^rounds x := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hh : (m:ℝ) < (2:ℝ)^rounds x :=
    calc
      (m:ℝ) ≤ C*x^2 := hm
      _ < x*x^2 := mul_lt_mul_of_pos_right hc (by positivity)
      _ = x^3 := by ring
      _ ≤ _ := he
  exact_mod_cast hh

theorem rounds_le (hh : 1 ≤ log x) : 2*(rounds x : ℝ)+1 ≤ constant*log x := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hr : 0 ≤ 3*log x/log 2 := div_nonneg (by linarith) hp.le
  have hk := Nat.ceil_lt_add_one hr
  unfold constant rounds
  linarith [show 2*(3*log x/log 2) = 6/log 2*log x by ring]

def boundR (p : ℕ) (x : ℝ) := log (4*p) + 4*log (constant*log x)

theorem log_rate (hp : 0 < p) (hh : 1 ≤ log x) :
    log ((p*rate (rounds x) : ℕ) : ℝ) ≤ boundR p x := by
  have he : ((p*rate (rounds x) : ℕ) : ℝ) =
      4*p*(2*(rounds x:ℝ)+1)^4 := by unfold rate; push_cast; ring
  rw [he,log_mul (by positivity) (by positivity),log_pow]
  unfold boundR
  push_cast
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (rounds_le hh)) (by norm_num))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
