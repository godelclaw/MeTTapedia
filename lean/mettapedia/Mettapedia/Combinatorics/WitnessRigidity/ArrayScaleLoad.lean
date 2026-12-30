import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleRoles

/-!
# A real-valued sufficient condition for the exact point cap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


theorem line_round (hs : 0 < s) (n : ℕ) :
    (s:ℝ) * group s n ≤ n+(s:ℝ)^2 := by
  have hh : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have he := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/s)).le hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at he
  unfold group
  nlinarith

theorem sufficient (hs : 0 < s) (hm : (m:ℝ) ≤ (1+ε)*s)
    (hu : ((b:ℝ)+r*(1+ε))*(n+(s:ℝ)^2) ≤ s*(u:ℝ)) :
    Capacity b r n s m (group s n) u := by
  have he := mul_le_mul_of_nonneg_left (line_round hs n)
    (by positivity : 0 ≤ (b:ℝ)*s)
  have he' := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (r:ℝ)*(n+(s:ℝ)^2))
  have hz : (s:ℝ)^2*(b*(group s n:ℝ)) + r*((n+(s:ℝ)^2)*m) ≤ (s:ℝ)^2*u := by
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)]
  unfold Capacity
  exact_mod_cast hz

theorem overhead (hp : 0 < p) (hu : 0 < u) (hy : 0 ≤ y)
    (h : y*((n:ℝ)/p+1+(s:ℝ)^2) ≤ X*((n:ℝ)/p))
    (hs : X/p * ratio n u ≤ s) :
    y*(group p n + (s:ℝ)^2) ≤ s*(u:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/p)
  calc
    _ ≤ y*((n:ℝ)/p+1+(s:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh.le _) hy
    _ ≤ _ := h
    _ = X/p * ratio n u * u := by rw [mul_assoc,ratio_eq n hu]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
