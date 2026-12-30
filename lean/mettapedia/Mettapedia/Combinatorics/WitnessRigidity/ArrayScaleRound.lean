import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadLower
import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyFinite

/-!
# Rounding the grid order while keeping all slope differences invertible
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def side (b : ℕ) (a x : ℝ) :=
  ⌈a*x / (b.factorial:ℝ)⌉₊ * b.factorial + 1

instance (b : ℕ) (a x : ℝ) : NeZero (side b a x) := ⟨Nat.succ_ne_zero _⟩

theorem good (b : ℕ) (a x : ℝ) : Good (side b a x) b :=
  factorial_good (by rw [side,Nat.add_sub_cancel]; exact dvd_mul_left _ _) (NeZero.pos (side b a x))

theorem side_ge (b : ℕ) (a x : ℝ) : a*x ≤ side b a x := by
  have hp : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hh := (div_le_iff₀ hp).mp (Nat.le_ceil (a*x / b.factorial))
  unfold side
  push_cast
  linarith

theorem side_le (b : ℕ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (side b a x:ℝ) ≤ a*x + (b.factorial:ℝ) + 1 := by
  have hp : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hh := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ a*x / b.factorial by positivity)).le hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
  unfold side
  push_cast
  linarith

theorem side_rate (b : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => (side b a x:ℝ)/x) atTop (𝓝 a) := by
  have hh : Tendsto (fun x : ℝ => a + (b.factorial+1)/x) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (tendsto_const_nhds (x := (b.factorial:ℝ)+1) |>.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (le_div_iff₀ hx).mpr (side_ge b a x)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
  linarith [side_le b ha.le hx.le]

theorem side_large (b : ℕ) (ha : 0 < a) : Tendsto (side b a) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop ((k:ℝ)/a)] with x hx
  exact_mod_cast ((div_le_iff₀' ha).mp hx).trans (side_ge b a x)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
