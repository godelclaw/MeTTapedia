import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleRound

/-!
# Group counts and slot capacity with integer ceilings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def group (p n : ℕ) := ⌈(n:ℝ)/p⌉₊
def chunks (p : ℕ) (x : ℝ) := side 1 (3/p) x

theorem group_ge (hp : 0 < p) (n : ℕ) : n ≤ p * group p n := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  exact_mod_cast (div_le_iff₀' hp').mp (Nat.le_ceil ((n:ℝ)/p))

theorem group_small (hp : 0 < p) (n : ℕ) : group p n ≤ n := by
  apply Nat.ceil_le.mpr
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ p from hp))

theorem ratio_eq (n : ℕ) (hu : 0 < u) : ratio n u * u = n :=
  div_mul_cancel₀ _ (by positivity)

theorem group_large (hp : 0 < p) (hu : 0 < u) (hx : (p:ℝ) < ratio n u) :
    2 ≤ group p n := by
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hh : p < n := by
    have := hx.trans_le (div_le_self (by positivity : 0 ≤ (n:ℝ)) hu')
    exact_mod_cast this
  have := group_ge hp n
  by_contra! h
  have := Nat.mul_le_mul_left p (show group p n ≤ 1 by omega)
  omega

theorem chunks_large (hp : 0 < p) (hx : (p:ℝ) < x) : 2 ≤ chunks p x := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hh : (3/(p:ℝ))*x > 3 := by rw [div_mul_eq_mul_div,gt_iff_lt,lt_div_iff₀ hp']; linarith
  have hh' : (3:ℝ) ≤ chunks p x := hh.le.trans (side_ge ..)
  have hc : 3 ≤ chunks p x := by exact_mod_cast hh'
  omega

theorem slots (hp : 0 < p) (hu : 2 ≤ u) :
    group p n ≤ chunks p (ratio n u)*(u/2) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ ratio n u := by unfold ratio; positivity
  have hh : (u:ℝ) ≤ 3*((u/2:ℕ):ℝ) := by exact_mod_cast (by omega : u ≤ 3*(u/2))
  have hg := side_ge 1 (3/p) (ratio n u)
  change 3/(p:ℝ)*ratio n u ≤ chunks p (ratio n u) at hg
  rw [div_mul_eq_mul_div,div_le_iff₀ hp'] at hg
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,div_le_iff₀ hp']
  linarith [mul_le_mul_of_nonneg_left hh hx,
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ ((u/2:ℕ):ℝ)),ratio_eq n (by omega : 0 < u)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
